/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G009.Coordinates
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
def q11EdgeS003G009082F00U : Rat := ((14550605662259960649621 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082F00LogArgument : Rat := ((213114778561368352496835121047555372327443641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082F00AtanArgument : Rat := ((14550605662259960649621 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082F00U_exact : q11EdgeS003G009082X + frequencyEdge 0 = q11EdgeS003G009082F00U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 2 + (1 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (14550605662259960649621 : Int) * 5053189428987880645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G009082X + frequencyEdge 0) = N3.frac (14550605662259960649621) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082F00U = N3.frac (14550605662259960649621) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14550605662259960649621 : Int) * 5053189428987880645000 = (14550605662259960649621 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X + frequencyEdge 0) = q11EdgeS003G009082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082F00LogArgument_exact : q11EdgeS003G009082F00U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082F00LogArgument := by
  have hBridge1 : q11EdgeS003G009082F00U = N3.frac (14550605662259960649621) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14550605662259960649621 : Int) * (14550605662259960649621 : Int) * (25534723405234863247855550288765616025000000 : Int) = (211720125138591628044612621047555372327443641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082F00U * q11EdgeS003G009082F00U) = N3.frac (211720125138591628044612621047555372327443641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00U ^ 2) = (q11EdgeS003G009082F00U * q11EdgeS003G009082F00U) := pow_two q11EdgeS003G009082F00U
  have hBridge8 : (q11EdgeS003G009082F00U ^ 2) = N3.frac (211720125138591628044612621047555372327443641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211720125138591628044612621047555372327443641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (213114778561368352496835121047555372327443641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082F00U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (213114778561368352496835121047555372327443641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082F00LogArgument = N3.frac (213114778561368352496835121047555372327443641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213114778561368352496835121047555372327443641 : Int) * 25534723405234863247855550288765616025000000 = (213114778561368352496835121047555372327443641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082F00U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082F00AtanArgument_exact : q11EdgeS003G009082F00U / q11EdgeS003G009082Y = q11EdgeS003G009082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G009082F00U = N3.frac (14550605662259960649621) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14550605662259960649621 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (14550605662259960649621 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082F00U / q11EdgeS003G009082Y) = N3.frac (14550605662259960649621) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082F00AtanArgument = N3.frac (14550605662259960649621) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14550605662259960649621 : Int) * 1180954454150000000000 = (14550605662259960649621 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082F00U / q11EdgeS003G009082Y) = q11EdgeS003G009082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082F00LogK : Int := 3
def q11EdgeS003G009082F00LogDown : Rat := ((1147076146863 : Rat) / 1099511627776)
def q11EdgeS003G009082F00LogUp : Rat := ((71692259179 : Rat) / 68719476736)
def q11EdgeS003G009082F00LogY : Rat := ((47564519087 : Rat) / 2246587774639)
theorem q11EdgeS003G009082F00LogK_exact : logRed q11EdgeS003G009082F00LogArgument = q11EdgeS003G009082F00LogK := by
  have hBridge1 : q11EdgeS003G009082F00LogArgument = N3.frac (213114778561368352496835121047555372327443641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-61451054418701783951546720658827897778039 : Int) * 213114778561368352496835121047555372327443641 + (512875258015107188290126740160753291849156 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082F00LogArgument.num = (213114778561368352496835121047555372327443641 : Int) ∧ q11EdgeS003G009082F00LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-61451054418701783951546720658827897778039) (512875258015107188290126740160753291849156) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 213114778561368352496835121047555372327443641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213114778561368352496835121047555372327443641 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213114778561368352496835121047555372327443641 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (204277787241878905982844402310124928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213114778561368352496835121047555372327443641 : Int) * 1 * (204277787241878905982844402310124928200000000 : Int) = (213114778561368352496835121047555372327443641 : Int) * 25534723405234863247855550288765616025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082F00LogArgument / pow2z (3 : Int)) = N3.frac (213114778561368352496835121047555372327443641) (204277787241878905982844402310124928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (204277787241878905982844402310124928200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204277787241878905982844402310124928199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213114778561368352496835121047555372327443641 : Int) * 3 ≤ (4 : Int) * 204277787241878905982844402310124928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177766813283410566440872246097833595817669077 rfl
  have hBridge42 : (q11EdgeS003G009082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (204277787241878905982844402310124928200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204277787241878905982844402310124928199999999 rfl
  have hInt45 : (2 : Int) * 204277787241878905982844402310124928200000000 ≤ (213114778561368352496835121047555372327443641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230788761200347245524816558522416260582330923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G009082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213114778561368352496835121047555372327443641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G009082F00LogDown_exact : rdn (q11EdgeS003G009082F00LogArgument / pow2z q11EdgeS003G009082F00LogK) = q11EdgeS003G009082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogArgument = N3.frac (213114778561368352496835121047555372327443641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (204277787241878905982844402310124928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213114778561368352496835121047555372327443641 : Int) * 1 * (204277787241878905982844402310124928200000000 : Int) = (213114778561368352496835121047555372327443641 : Int) * 25534723405234863247855550288765616025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F00LogArgument / pow2z q11EdgeS003G009082F00LogK) = N3.frac (213114778561368352496835121047555372327443641) (204277787241878905982844402310124928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (204277787241878905982844402310124928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1147076146863 : Int) * 204277787241878905982844402310124928200000000 ≤ (213114778561368352496835121047555372327443641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17749100487542848517287121420773156210172416 rfl
  have hInt18 : (213114778561368352496835121047555372327443641 : Int) * 1099511627776 < ((1147076146863 : Int)+1) * 204277787241878905982844402310124928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186528686754336057465557280889351771989827583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082F00LogArgument / pow2z q11EdgeS003G009082F00LogK)) = N3.frac (1147076146863) 1099511627776 := root129_rdn_cert (1147076146863 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F00LogDown = N3.frac (1147076146863) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1147076146863 : Int) * 1099511627776 = (1147076146863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082F00LogArgument / pow2z q11EdgeS003G009082F00LogK)) = q11EdgeS003G009082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F00LogUp_exact : rup (q11EdgeS003G009082F00LogArgument / pow2z q11EdgeS003G009082F00LogK) = q11EdgeS003G009082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogArgument = N3.frac (213114778561368352496835121047555372327443641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (204277787241878905982844402310124928200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213114778561368352496835121047555372327443641 : Int) * 1 * (204277787241878905982844402310124928200000000 : Int) = (213114778561368352496835121047555372327443641 : Int) * 25534723405234863247855550288765616025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F00LogArgument / pow2z q11EdgeS003G009082F00LogK) = N3.frac (213114778561368352496835121047555372327443641) (204277787241878905982844402310124928200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (204277787241878905982844402310124928200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1147076146864 : Int)-1) * 204277787241878905982844402310124928200000000 < (213114778561368352496835121047555372327443641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17749100487542848517287121420773156210172415 rfl
  have hInt18 : (213114778561368352496835121047555372327443641 : Int) * 1099511627776 ≤ (1147076146864 : Int) * 204277787241878905982844402310124928200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186528686754336057465557280889351771989827584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082F00LogArgument / pow2z q11EdgeS003G009082F00LogK)) = N3.frac (1147076146864) 1099511627776 := root129_rup_cert (1147076146864 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F00LogUp = N3.frac (71692259179) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1147076146864 : Int) * 68719476736 = (71692259179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082F00LogArgument / pow2z q11EdgeS003G009082F00LogK)) = q11EdgeS003G009082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F00LogY_exact : logCoordinate q11EdgeS003G009082F00LogDown = q11EdgeS003G009082F00LogY := by
  have hBridge1 : q11EdgeS003G009082F00LogDown = N3.frac (1147076146863) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1147076146863 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (47564519087 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082F00LogDown - (1 : Rat)) = N3.frac (47564519087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1147076146863 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2246587774639 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082F00LogDown + (1 : Rat)) = N3.frac (2246587774639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47564519087 : Int) * 1099511627776 * (2246587774639 : Int) = (47564519087 : Int) * 1099511627776 * (2246587774639 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082F00LogDown - (1 : Rat)) / (q11EdgeS003G009082F00LogDown + (1 : Rat))) = N3.frac (47564519087) (2246587774639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082F00LogDown = ((q11EdgeS003G009082F00LogDown - (1 : Rat)) / (q11EdgeS003G009082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082F00LogDown = N3.frac (47564519087) (2246587774639) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt23 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47564519087 : Int) * 2246587774639 = (47564519087 : Int) * 2246587774639 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082F00LogDown = q11EdgeS003G009082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082F00LogH0 : Rat := ((11350161852957622068279171320733489914350011450723885875079264407333544296109506447929577426058349143358761820211001370477502188 : Rat) / 11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465)
def q11EdgeS003G009082F00LogH1 : Rat := ((749697286720360414276391923822828961380131045606816092351340408602542025987726813364962890051789082467 : Rat) / 2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665)
def q11EdgeS003G009082F00LogH2 : Rat := ((89127691861454763663658184811437380897635555130795755745566101227456745028448 : Rat) / 445495771642912437007893917546692763375573019455504455120641539525037046997865)
def q11EdgeS003G009082F00LogH3 : Rat := ((2522784768832794816539321591057316620708948101484975 : Rat) / 17653336497198609258570861551375912540565018722887413)
def q11EdgeS003G009082F00LogH4 : Rat := ((55539084372015355053205652 : Rat) / 499668506286584010906451779)
def q11EdgeS003G009082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F00LogP1 : Rat := ((2262383475977587313569 : Rat) / 5047156629157414251580321)
def q11EdgeS003G009082F00LogP2 : Rat := ((5118378992376430393131974700201054331517761 : Rat) / 25473790039247632407750160968796410592445914463041)
def q11EdgeS003G009082F00LogP3 : Rat := ((11579736056143249469894812775068554192448577023529334102399799009 : Rat) / 128570208266352795673273857877833409343599717014575600323417471724397416161)
def q11EdgeS003G009082F00LogP4 : Rat := ((26197803509600362896455700618842642358925120198102148289632082949515453744213858453121 : Rat) / 648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681)
def q11EdgeS003G009082F00LogP5 : Rat := ((59269477767027505225303251814350499777757320264178079977356238533522117914046892506386120938481580313698849 : Rat) / 3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601)
def q11EdgeS003G009082F00LogP6 : Rat := ((134090287129944017239108220448286654579740164126269432854681342835278786694629807384785643674982744038474541316978849083597382081 : Rat) / 16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921)
theorem q11EdgeS003G009082F00LogH6_exact : hsum (q11EdgeS003G009082F00LogY ^ 2) 6 0 = q11EdgeS003G009082F00LogH6 := by
  have hBridge1 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt2 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge6 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge8 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082F00LogH5_exact : hsum (q11EdgeS003G009082F00LogY ^ 2) 5 1 = q11EdgeS003G009082F00LogH5 := by
  have hBridge1 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt2 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge6 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge8 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2262383475977587313569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5047156629157414251580321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH6)) = q11EdgeS003G009082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 5 0 q11EdgeS003G009082F00LogH6 q11EdgeS003G009082F00LogH5 q11EdgeS003G009082F00LogH6_exact hBridge32
theorem q11EdgeS003G009082F00LogH4_exact : hsum (q11EdgeS003G009082F00LogY ^ 2) 4 2 = q11EdgeS003G009082F00LogH4 := by
  have hBridge1 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt2 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge6 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge8 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogH4 = N3.frac (55539084372015355053205652) (499668506286584010906451779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55518722920731556767383531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2262383475977587313569 : Int) * (1 : Int) * (55518722920731556767383531 : Int) = (2262383475977587313569 : Int) * 5047156629157414251580321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH5) = N3.frac (2262383475977587313569) (55518722920731556767383531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55518722920731556767383531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (499668506286584010906451779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55518722920731556767383531 + (2262383475977587313569 : Int) * 9) * (499668506286584010906451779 : Int) = (55539084372015355053205652 : Int) * 9 * 55518722920731556767383531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH5)) = N3.frac (55539084372015355053205652) (499668506286584010906451779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (499668506286584010906451779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (499668506286584010906451779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55539084372015355053205652 : Int) * 499668506286584010906451779 = (55539084372015355053205652 : Int) * 499668506286584010906451779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH5)) = q11EdgeS003G009082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 4 1 q11EdgeS003G009082F00LogH5 q11EdgeS003G009082F00LogH4 q11EdgeS003G009082F00LogH5_exact hBridge32
theorem q11EdgeS003G009082F00LogH3_exact : hsum (q11EdgeS003G009082F00LogY ^ 2) 3 3 = q11EdgeS003G009082F00LogH3 := by
  have hBridge1 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt2 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge6 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge8 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogH3 = N3.frac (2522784768832794816539321591057316620708948101484975) (17653336497198609258570861551375912540565018722887413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F00LogH4 = N3.frac (55539084372015355053205652) (499668506286584010906451779) := rfl
  have hInt19 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (499668506286584010906451779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2521905213885515608367265935910844648652145531841059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2262383475977587313569 : Int) * (55539084372015355053205652 : Int) * (2521905213885515608367265935910844648652145531841059 : Int) = (125650706754172596007950735210281722400367091988 : Int) * 5047156629157414251580321 * 499668506286584010906451779 := rfl
  have hBridge23 : ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH4) = N3.frac (125650706754172596007950735210281722400367091988) (2521905213885515608367265935910844648652145531841059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2521905213885515608367265935910844648652145531841059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17653336497198609258570861551375912540565018722887413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2521905213885515608367265935910844648652145531841059 + (125650706754172596007950735210281722400367091988 : Int) * 7) * (17653336497198609258570861551375912540565018722887413 : Int) = (2522784768832794816539321591057316620708948101484975 : Int) * 7 * 2521905213885515608367265935910844648652145531841059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH4)) = N3.frac (2522784768832794816539321591057316620708948101484975) (17653336497198609258570861551375912540565018722887413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17653336497198609258570861551375912540565018722887413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17653336497198609258570861551375912540565018722887413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2522784768832794816539321591057316620708948101484975 : Int) * 17653336497198609258570861551375912540565018722887413 = (2522784768832794816539321591057316620708948101484975 : Int) * 17653336497198609258570861551375912540565018722887413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH4)) = q11EdgeS003G009082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 3 2 q11EdgeS003G009082F00LogH4 q11EdgeS003G009082F00LogH3 q11EdgeS003G009082F00LogH4_exact hBridge32
theorem q11EdgeS003G009082F00LogH2_exact : hsum (q11EdgeS003G009082F00LogY ^ 2) 2 4 = q11EdgeS003G009082F00LogH2 := by
  have hBridge1 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt2 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge6 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge8 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogH2 = N3.frac (89127691861454763663658184811437380897635555130795755745566101227456745028448) (445495771642912437007893917546692763375573019455504455120641539525037046997865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F00LogH3 = N3.frac (2522784768832794816539321591057316620708948101484975) (17653336497198609258570861551375912540565018722887413) := rfl
  have hInt19 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17653336497198609258570861551375912540565018722887413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89099154328582487401578783509338552675114603891100891024128307905007409399573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2262383475977587313569 : Int) * (2522784768832794816539321591057316620708948101484975 : Int) * (89099154328582487401578783509338552675114603891100891024128307905007409399573 : Int) = (5707506574455252415880260419765644504190247938972944287558664489867125775 : Int) * 5047156629157414251580321 * 17653336497198609258570861551375912540565018722887413 := rfl
  have hBridge23 : ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH3) = N3.frac (5707506574455252415880260419765644504190247938972944287558664489867125775) (89099154328582487401578783509338552675114603891100891024128307905007409399573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89099154328582487401578783509338552675114603891100891024128307905007409399573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (445495771642912437007893917546692763375573019455504455120641539525037046997865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89099154328582487401578783509338552675114603891100891024128307905007409399573 + (5707506574455252415880260419765644504190247938972944287558664489867125775 : Int) * 5) * (445495771642912437007893917546692763375573019455504455120641539525037046997865 : Int) = (89127691861454763663658184811437380897635555130795755745566101227456745028448 : Int) * 5 * 89099154328582487401578783509338552675114603891100891024128307905007409399573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH3)) = N3.frac (89127691861454763663658184811437380897635555130795755745566101227456745028448) (445495771642912437007893917546692763375573019455504455120641539525037046997865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (445495771642912437007893917546692763375573019455504455120641539525037046997865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (445495771642912437007893917546692763375573019455504455120641539525037046997865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89127691861454763663658184811437380897635555130795755745566101227456745028448 : Int) * 445495771642912437007893917546692763375573019455504455120641539525037046997865 = (89127691861454763663658184811437380897635555130795755745566101227456745028448 : Int) * 445495771642912437007893917546692763375573019455504455120641539525037046997865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH3)) = q11EdgeS003G009082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 2 3 q11EdgeS003G009082F00LogH3 q11EdgeS003G009082F00LogH2 q11EdgeS003G009082F00LogH3_exact hBridge32
theorem q11EdgeS003G009082F00LogH1_exact : hsum (q11EdgeS003G009082F00LogY ^ 2) 1 5 = q11EdgeS003G009082F00LogH1 := by
  have hBridge1 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt2 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge6 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge8 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogH1 = N3.frac (749697286720360414276391923822828961380131045606816092351340408602542025987726813364962890051789082467) (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F00LogH2 = N3.frac (89127691861454763663658184811437380897635555130795755745566101227456745028448) (445495771642912437007893917546692763375573019455504455120641539525037046997865) := rfl
  have hInt19 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (445495771642912437007893917546692763375573019455504455120641539525037046997865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2262383475977587313569 : Int) * (89127691861454763663658184811437380897635555130795755745566101227456745028448 : Int) * (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 : Int) = (201641017319377347624135922716065322704983334517548721523237669217710417811711712891309476801410912 : Int) * 5047156629157414251580321 * 445495771642912437007893917546692763375573019455504455120641539525037046997865 := rfl
  have hBridge23 : ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH2) = N3.frac (201641017319377347624135922716065322704983334517548721523237669217710417811711712891309476801410912) (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 + (201641017319377347624135922716065322704983334517548721523237669217710417811711712891309476801410912 : Int) * 3) * (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 : Int) = (749697286720360414276391923822828961380131045606816092351340408602542025987726813364962890051789082467 : Int) * 3 * 2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH2)) = N3.frac (749697286720360414276391923822828961380131045606816092351340408602542025987726813364962890051789082467) (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (749697286720360414276391923822828961380131045606816092351340408602542025987726813364962890051789082467 : Int) * 2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 = (749697286720360414276391923822828961380131045606816092351340408602542025987726813364962890051789082467 : Int) * 2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH2)) = q11EdgeS003G009082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 1 4 q11EdgeS003G009082F00LogH2 q11EdgeS003G009082F00LogH1 q11EdgeS003G009082F00LogH2_exact hBridge32
theorem q11EdgeS003G009082F00LogH0_exact : hsum (q11EdgeS003G009082F00LogY ^ 2) 0 6 = q11EdgeS003G009082F00LogH0 := by
  have hBridge1 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt2 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge6 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge8 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F00LogH0 = N3.frac (11350161852957622068279171320733489914350011450723885875079264407333544296109506447929577426058349143358761820211001370477502188) (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F00LogH1 = N3.frac (749697286720360414276391923822828961380131045606816092351340408602542025987726813364962890051789082467) (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665) := rfl
  have hInt19 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2262383475977587313569 : Int) * (749697286720360414276391923822828961380131045606816092351340408602542025987726813364962890051789082467 : Int) * (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 : Int) = (1696102753461374903817988647008136965845948727984704834187688797679324001129647532021065625683932631193859837236117929094723 : Int) * 5047156629157414251580321 * 2248486937109123110786303363700338688172278186816895630889451512799972946709745304956214741724963014665 := rfl
  have hBridge23 : ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH1) = N3.frac (1696102753461374903817988647008136965845948727984704834187688797679324001129647532021065625683932631193859837236117929094723) (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 + (1696102753461374903817988647008136965845948727984704834187688797679324001129647532021065625683932631193859837236117929094723 : Int) * 1) * (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 : Int) = (11350161852957622068279171320733489914350011450723885875079264407333544296109506447929577426058349143358761820211001370477502188 : Int) * 1 * 11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH1)) = N3.frac (11350161852957622068279171320733489914350011450723885875079264407333544296109506447929577426058349143358761820211001370477502188) (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11350161852957622068279171320733489914350011450723885875079264407333544296109506447929577426058349143358761820211001370477502188 : Int) * 11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 = (11350161852957622068279171320733489914350011450723885875079264407333544296109506447929577426058349143358761820211001370477502188 : Int) * 11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F00LogY ^ 2) * q11EdgeS003G009082F00LogH1)) = q11EdgeS003G009082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 0 5 q11EdgeS003G009082F00LogH1 q11EdgeS003G009082F00LogH0 q11EdgeS003G009082F00LogH1_exact hBridge32
theorem q11EdgeS003G009082F00LogP0_exact : (q11EdgeS003G009082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F00LogP0 := by
  have hBridge1 : q11EdgeS003G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082F00LogP1_exact : (q11EdgeS003G009082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F00LogP1 := by
  have hBridge1 : q11EdgeS003G009082F00LogP1 = N3.frac (2262383475977587313569) (5047156629157414251580321) := rfl
  have hBridge2 : q11EdgeS003G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt4 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge8 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge10 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2262383475977587313569 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 1 * 5047156629157414251580321 := rfl
  have hBridge15 : (q11EdgeS003G009082F00LogP0 * (q11EdgeS003G009082F00LogY ^ 2)) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2262383475977587313569 : Int) * 5047156629157414251580321 = (2262383475977587313569 : Int) * 5047156629157414251580321 := rfl
  have hBridge19 : (q11EdgeS003G009082F00LogP0 * (q11EdgeS003G009082F00LogY ^ 2)) = q11EdgeS003G009082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 0 q11EdgeS003G009082F00LogP0 q11EdgeS003G009082F00LogP1 q11EdgeS003G009082F00LogP0_exact hBridge19
theorem q11EdgeS003G009082F00LogP2_exact : (q11EdgeS003G009082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F00LogP2 := by
  have hBridge1 : q11EdgeS003G009082F00LogP2 = N3.frac (5118378992376430393131974700201054331517761) (25473790039247632407750160968796410592445914463041) := rfl
  have hBridge2 : q11EdgeS003G009082F00LogP1 = N3.frac (2262383475977587313569) (5047156629157414251580321) := rfl
  have hBridge3 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt4 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge8 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge10 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge9.trans hBridge8
  have hInt11 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25473790039247632407750160968796410592445914463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2262383475977587313569 : Int) * (2262383475977587313569 : Int) * (25473790039247632407750160968796410592445914463041 : Int) = (5118378992376430393131974700201054331517761 : Int) * 5047156629157414251580321 * 5047156629157414251580321 := rfl
  have hBridge15 : (q11EdgeS003G009082F00LogP1 * (q11EdgeS003G009082F00LogY ^ 2)) = N3.frac (5118378992376430393131974700201054331517761) (25473790039247632407750160968796410592445914463041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25473790039247632407750160968796410592445914463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25473790039247632407750160968796410592445914463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5118378992376430393131974700201054331517761 : Int) * 25473790039247632407750160968796410592445914463041 = (5118378992376430393131974700201054331517761 : Int) * 25473790039247632407750160968796410592445914463041 := rfl
  have hBridge19 : (q11EdgeS003G009082F00LogP1 * (q11EdgeS003G009082F00LogY ^ 2)) = q11EdgeS003G009082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 1 q11EdgeS003G009082F00LogP1 q11EdgeS003G009082F00LogP2 q11EdgeS003G009082F00LogP1_exact hBridge19
theorem q11EdgeS003G009082F00LogP3_exact : (q11EdgeS003G009082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F00LogP3 := by
  have hBridge1 : q11EdgeS003G009082F00LogP3 = N3.frac (11579736056143249469894812775068554192448577023529334102399799009) (128570208266352795673273857877833409343599717014575600323417471724397416161) := rfl
  have hBridge2 : q11EdgeS003G009082F00LogP2 = N3.frac (5118378992376430393131974700201054331517761) (25473790039247632407750160968796410592445914463041) := rfl
  have hBridge3 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt4 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge8 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge10 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge9.trans hBridge8
  have hInt11 : (25473790039247632407750160968796410592445914463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128570208266352795673273857877833409343599717014575600323417471724397416161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5118378992376430393131974700201054331517761 : Int) * (2262383475977587313569 : Int) * (128570208266352795673273857877833409343599717014575600323417471724397416161 : Int) = (11579736056143249469894812775068554192448577023529334102399799009 : Int) * 25473790039247632407750160968796410592445914463041 * 5047156629157414251580321 := rfl
  have hBridge15 : (q11EdgeS003G009082F00LogP2 * (q11EdgeS003G009082F00LogY ^ 2)) = N3.frac (11579736056143249469894812775068554192448577023529334102399799009) (128570208266352795673273857877833409343599717014575600323417471724397416161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128570208266352795673273857877833409343599717014575600323417471724397416161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128570208266352795673273857877833409343599717014575600323417471724397416161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11579736056143249469894812775068554192448577023529334102399799009 : Int) * 128570208266352795673273857877833409343599717014575600323417471724397416161 = (11579736056143249469894812775068554192448577023529334102399799009 : Int) * 128570208266352795673273857877833409343599717014575600323417471724397416161 := rfl
  have hBridge19 : (q11EdgeS003G009082F00LogP2 * (q11EdgeS003G009082F00LogY ^ 2)) = q11EdgeS003G009082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 2 q11EdgeS003G009082F00LogP2 q11EdgeS003G009082F00LogP3 q11EdgeS003G009082F00LogP2_exact hBridge19
theorem q11EdgeS003G009082F00LogP4_exact : (q11EdgeS003G009082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F00LogP4 := by
  have hBridge1 : q11EdgeS003G009082F00LogP4 = N3.frac (26197803509600362896455700618842642358925120198102148289632082949515453744213858453121) (648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681) := rfl
  have hBridge2 : q11EdgeS003G009082F00LogP3 = N3.frac (11579736056143249469894812775068554192448577023529334102399799009) (128570208266352795673273857877833409343599717014575600323417471724397416161) := rfl
  have hBridge3 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt4 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge8 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge10 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge9.trans hBridge8
  have hInt11 : (128570208266352795673273857877833409343599717014575600323417471724397416161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11579736056143249469894812775068554192448577023529334102399799009 : Int) * (2262383475977587313569 : Int) * (648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681 : Int) = (26197803509600362896455700618842642358925120198102148289632082949515453744213858453121 : Int) * 128570208266352795673273857877833409343599717014575600323417471724397416161 * 5047156629157414251580321 := rfl
  have hBridge15 : (q11EdgeS003G009082F00LogP3 * (q11EdgeS003G009082F00LogY ^ 2)) = N3.frac (26197803509600362896455700618842642358925120198102148289632082949515453744213858453121) (648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26197803509600362896455700618842642358925120198102148289632082949515453744213858453121 : Int) * 648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681 = (26197803509600362896455700618842642358925120198102148289632082949515453744213858453121 : Int) * 648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681 := rfl
  have hBridge19 : (q11EdgeS003G009082F00LogP3 * (q11EdgeS003G009082F00LogY ^ 2)) = q11EdgeS003G009082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 3 q11EdgeS003G009082F00LogP3 q11EdgeS003G009082F00LogP4 q11EdgeS003G009082F00LogP3_exact hBridge19
theorem q11EdgeS003G009082F00LogP5_exact : (q11EdgeS003G009082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F00LogP5 := by
  have hBridge1 : q11EdgeS003G009082F00LogP5 = N3.frac (59269477767027505225303251814350499777757320264178079977356238533522117914046892506386120938481580313698849) (3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601) := rfl
  have hBridge2 : q11EdgeS003G009082F00LogP4 = N3.frac (26197803509600362896455700618842642358925120198102148289632082949515453744213858453121) (648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681) := rfl
  have hBridge3 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt4 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge8 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge10 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge9.trans hBridge8
  have hInt11 : (648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26197803509600362896455700618842642358925120198102148289632082949515453744213858453121 : Int) * (2262383475977587313569 : Int) * (3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601 : Int) = (59269477767027505225303251814350499777757320264178079977356238533522117914046892506386120938481580313698849 : Int) * 648913978963671893444820595584513329919849404564760643835339541933614126034558529568893143354967681 * 5047156629157414251580321 := rfl
  have hBridge15 : (q11EdgeS003G009082F00LogP4 * (q11EdgeS003G009082F00LogY ^ 2)) = N3.frac (59269477767027505225303251814350499777757320264178079977356238533522117914046892506386120938481580313698849) (3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59269477767027505225303251814350499777757320264178079977356238533522117914046892506386120938481580313698849 : Int) * 3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601 = (59269477767027505225303251814350499777757320264178079977356238533522117914046892506386120938481580313698849 : Int) * 3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601 := rfl
  have hBridge19 : (q11EdgeS003G009082F00LogP4 * (q11EdgeS003G009082F00LogY ^ 2)) = q11EdgeS003G009082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 4 q11EdgeS003G009082F00LogP4 q11EdgeS003G009082F00LogP5 q11EdgeS003G009082F00LogP4_exact hBridge19
theorem q11EdgeS003G009082F00LogP6_exact : (q11EdgeS003G009082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F00LogP6 := by
  have hBridge1 : q11EdgeS003G009082F00LogP6 = N3.frac (134090287129944017239108220448286654579740164126269432854681342835278786694629807384785643674982744038474541316978849083597382081) (16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921) := rfl
  have hBridge2 : q11EdgeS003G009082F00LogP5 = N3.frac (59269477767027505225303251814350499777757320264178079977356238533522117914046892506386120938481580313698849) (3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601) := rfl
  have hBridge3 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hInt4 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge8 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge10 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge9.trans hBridge8
  have hInt11 : (3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59269477767027505225303251814350499777757320264178079977356238533522117914046892506386120938481580313698849 : Int) * (2262383475977587313569 : Int) * (16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921 : Int) = (134090287129944017239108220448286654579740164126269432854681342835278786694629807384785643674982744038474541316978849083597382081 : Int) * 3275170490679411455519582491222649863602933766809783887516616657586108217058694603289338054958922138738114851478720130605601 * 5047156629157414251580321 := rfl
  have hBridge15 : (q11EdgeS003G009082F00LogP5 * (q11EdgeS003G009082F00LogY ^ 2)) = N3.frac (134090287129944017239108220448286654579740164126269432854681342835278786694629807384785643674982744038474541316978849083597382081) (16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134090287129944017239108220448286654579740164126269432854681342835278786694629807384785643674982744038474541316978849083597382081 : Int) * 16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921 = (134090287129944017239108220448286654579740164126269432854681342835278786694629807384785643674982744038474541316978849083597382081 : Int) * 16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921 := rfl
  have hBridge19 : (q11EdgeS003G009082F00LogP5 * (q11EdgeS003G009082F00LogY ^ 2)) = q11EdgeS003G009082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00LogY ^ 2) 5 q11EdgeS003G009082F00LogP5 q11EdgeS003G009082F00LogP6 q11EdgeS003G009082F00LogP5_exact hBridge19
def q11EdgeS003G009082F00LogPositive : QI := ⟨((291616825099 : Rat) / 137438953472), ((1166467300397 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082F00LogPositive_exact : logPos q11EdgeS003G009082F00LogArgument q11EdgeS003G009082F00LogK = q11EdgeS003G009082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082F00LogArgument q11EdgeS003G009082F00LogK q11EdgeS003G009082F00LogDown q11EdgeS003G009082F00LogUp q11EdgeS003G009082F00LogY q11EdgeS003G009082F00LogH0 q11EdgeS003G009082F00LogP6 q11EdgeS003G009082F00LogPositive
    q11EdgeS003G009082F00LogDown_exact q11EdgeS003G009082F00LogUp_exact q11EdgeS003G009082F00LogY_exact q11EdgeS003G009082F00LogH0_exact q11EdgeS003G009082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F00LogDown = N3.frac (1147076146863) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082F00LogUp = N3.frac (71692259179) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G009082F00LogY = N3.frac (47564519087) (2246587774639) := rfl
  have hBridge7 : q11EdgeS003G009082F00LogH0 = N3.frac (11350161852957622068279171320733489914350011450723885875079264407333544296109506447929577426058349143358761820211001370477502188) (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465) := rfl
  have hBridge8 : q11EdgeS003G009082F00LogP6 = N3.frac (134090287129944017239108220448286654579740164126269432854681342835278786694629807384785643674982744038474541316978849083597382081) (16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1147076146863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147076146862 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2246587774639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2246587774638 rfl
  have hInt15 : (0 : Int) * 2246587774639 ≤ (47564519087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47564519087 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G009082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47564519087 : Int) * (11350161852957622068279171320733489914350011450723885875079264407333544296109506447929577426058349143358761820211001370477502188 : Int) * (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 : Int) = (539864990095542102268797061529571079871223114846624829672017369540536110447660599284695957113596679004997925886113037053460311125210262356 : Int) * 2246587774639 * 11348465750204160693375353332086481777384165501995901170245076718535864972108376800397556360432665210727567960373765252548407465 := rfl
  have hBridge21 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0) = N3.frac (539864990095542102268797061529571079871223114846624829672017369540536110447660599284695957113596679004997925886113037053460311125210262356) (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (539864990095542102268797061529571079871223114846624829672017369540536110447660599284695957113596679004997925886113037053460311125210262356 : Int) * (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 : Int) = (1079729980191084204537594123059142159742446229693249659344034739081072220895321198569391914227193358009995851772226074106920622250420524712 : Int) * 1 * 25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) = N3.frac (1079729980191084204537594123059142159742446229693249659344034739081072220895321198569391914227193358009995851772226074106920622250420524712) (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37136766417111543709425605730354406957998251506290606301979857989431755699232683380928163352119943345833114732583453947239179463795986492873992230392566859745519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47564519087 : Int) * (134090287129944017239108220448286654579740164126269432854681342835278786694629807384785643674982744038474541316978849083597382081 : Int) * (37136766417111543709425605730354406957998251506290606301979857989431755699232683380928163352119943345833114732583453947239179463795986492873992230392566859745519 : Int) = (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047 : Int) * 2246587774639 * 16530298453653332753132451659599733202996600118405068301737771027601666282634732537418575509754142192309561581232767848593945392201914202733023977921 := rfl
  have hBridge31 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) = N3.frac (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047) (37136766417111543709425605730354406957998251506290606301979857989431755699232683380928163352119943345833114732583453947239179463795986492873992230392566859745519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2246587774639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47564519087 : Int) * (47564519087 : Int) * (5047156629157414251580321 : Int) = (2262383475977587313569 : Int) * 2246587774639 * 2246587774639 := rfl
  have hBridge36 : (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) = N3.frac (2262383475977587313569) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G009082F00LogY ^ 2) = (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogY) := pow_two q11EdgeS003G009082F00LogY
  have hBridge38 : (q11EdgeS003G009082F00LogY ^ 2) = N3.frac (2262383475977587313569) (5047156629157414251580321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5047156629157414251580321 - (2262383475977587313569 : Int) * 1) * (5047156629157414251580321 : Int) = (5044894245681436664266752 : Int) * 1 * 5047156629157414251580321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2)) = N3.frac (5044894245681436664266752) (5047156629157414251580321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37136766417111543709425605730354406957998251506290606301979857989431755699232683380928163352119943345833114732583453947239179463795986492873992230392566859745519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5047156629157414251580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37120119894551109782867147306877818492864517916320329234166756395183670182575303936513941201960958558862690548323104290923175526109274645227436188008732927459328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5044894245681436664266752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047 : Int) * 5047156629157414251580321 * (37120119894551109782867147306877818492864517916320329234166756395183670182575303936513941201960958558862690548323104290923175526109274645227436188008732927459328 : Int) = (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047 : Int) * 37136766417111543709425605730354406957998251506290606301979857989431755699232683380928163352119943345833114732583453947239179463795986492873992230392566859745519 * (5044894245681436664266752 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))) = N3.frac (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047) (37120119894551109782867147306877818492864517916320329234166756395183670182575303936513941201960958558862690548323104290923175526109274645227436188008732927459328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (37120119894551109782867147306877818492864517916320329234166756395183670182575303936513941201960958558862690548323104290923175526109274645227436188008732927459328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047 : Int) * (18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664 : Int) = (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047 : Int) * 1 * 37120119894551109782867147306877818492864517916320329234166756395183670182575303936513941201960958558862690548323104290923175526109274645227436188008732927459328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2)))) = N3.frac (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047) (18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G009082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G009082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G009082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G009082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((71692259179 : Int) * 1099511627776 - (1147076146863 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G009082F00LogUp - q11EdgeS003G009082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1147076146863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1147076146863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1147076146863 : Int) = (1 : Int) * 1099511627776 * (1147076146863 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G009082F00LogUp - q11EdgeS003G009082F00LogDown) / q11EdgeS003G009082F00LogDown) = N3.frac (1) (1147076146863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1079729980191084204537594123059142159742446229693249659344034739081072220895321198569391914227193358009995851772226074106920622250420524712 : Int) * 18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664 - (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047 : Int) * 25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135) * (7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640 : Int) = (302617975775318461097118388209805966141072495188408406032340584944736764205076738225134554879751492772715624375336699143253519481838913803265196136823187197513873 : Int) * 25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 * 18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) = N3.frac (302617975775318461097118388209805966141072495188408406032340584944736764205076738225134554879751492772715624375336699143253519481838913803265196136823187197513873) (7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G009082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((302617975775318461097118388209805966141072495188408406032340584944736764205076738225134554879751492772715624375336699143253519481838913803265196136823187197513873 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640) * (681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 : Int) = (1445915551079937679979369526113491455591069886023911975698185673115678935411947636084138873397581077308137100415112046669830030830586362544430885118689706133995524331501575741889 : Int) * 7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) + ((q11EdgeS003G009082F00LogK : Rat) * L2.lo)) = N3.frac (1445915551079937679979369526113491455591069886023911975698185673115678935411947636084138873397581077308137100415112046669830030830586362544430885118689706133995524331501575741889) (681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (793958119966787625911325095174886673319602188765740375286344511785872945571749556419881520153053835842340881172466397333634587641781707689586829576853454281768960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1079729980191084204537594123059142159742446229693249659344034739081072220895321198569391914227193358009995851772226074106920622250420524712 : Int) * 18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664 + (6377940021573532657211019994371134278205427000084455117121155628591408546702921113752770301982297553213657782835010584412060138614956280047 : Int) * 25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135) * (793958119966787625911325095174886673319602188765740375286344511785872945571749556419881520153053835842340881172466397333634587641781707689586829576853454281768960 : Int) = (33624219530590940122447711336268620698569442287119353269617640414977977182806669784349993273412526892256139723095896473247559552735763550362498049284078170350007 : Int) * 25495324415318075032048890271862502650948317773725045922960262787341317449997948039935641234278001526972160894184733413400110550417765280135 * 18560059947275554891433573653438909246432258958160164617083378197591835091287651968256970600980479279431345274161552145461587763054637322613718094004366463729664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) = N3.frac (33624219530590940122447711336268620698569442287119353269617640414977977182806669784349993273412526892256139723095896473247559552735763550362498049284078170350007) (793958119966787625911325095174886673319602188765740375286344511785872945571749556419881520153053835842340881172466397333634587641781707689586829576853454281768960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (793958119966787625911325095174886673319602188765740375286344511785872945571749556419881520153053835842340881172466397333634587641781707689586829576853454281768960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1147076146863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((33624219530590940122447711336268620698569442287119353269617640414977977182806669784349993273412526892256139723095896473247559552735763550362498049284078170350007 : Int) * 1147076146863 + (1 : Int) * 793958119966787625911325095174886673319602188765740375286344511785872945571749556419881520153053835842340881172466397333634587641781707689586829576853454281768960) * (7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640 : Int) = (302617975781547884579487973614702692667398303130963357209989283220538325940787666031760516646768187707589557780536262524428308847469910238166524314665488085823343 : Int) * 793958119966787625911325095174886673319602188765740375286344511785872945571749556419881520153053835842340881172466397333634587641781707689586829576853454281768960 * 1147076146863 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) + ((q11EdgeS003G009082F00LogUp - q11EdgeS003G009082F00LogDown) / q11EdgeS003G009082F00LogDown)) = N3.frac (302617975781547884579487973614702692667398303130963357209989283220538325940787666031760516646768187707589557780536262524428308847469910238166524314665488085823343) (7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G009082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((302617975781547884579487973614702692667398303130963357209989283220538325940787666031760516646768187707589557780536262524428308847469910238166524314665488085823343 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640) * (681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 : Int) = (1445915551080531764099529290846233764439062934263837063756397758588975725713122012536093193475234383597639314317521792548900121425573048217468362806923120497468302117620564090431 : Int) * 7145623079701088633201925856573980059876419698891663377577100606072856510145746007778933681377484522581067930552197576002711288776035369206281466191681088535920640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) + ((q11EdgeS003G009082F00LogUp - q11EdgeS003G009082F00LogDown) / q11EdgeS003G009082F00LogDown)) + ((q11EdgeS003G009082F00LogK : Rat) * L2.hi)) = N3.frac (1445915551080531764099529290846233764439062934263837063756397758588975725713122012536093193475234383597639314317521792548900121425573048217468362806923120497468302117620564090431) (681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2332934600792 : Int) * 681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 ≤ (1445915551079937679979369526113491455591069886023911975698185673115678935411947636084138873397581077308137100415112046669830030830586362544430885118689706133995524331501575741889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251744302410828484792614936346511728543732892390600013227761532439577355892524943571514666485192800591241403959452470100433840341345872069078728782646263339911778273329219108864 rfl
  have hInt114 : (1445915551079937679979369526113491455591069886023911975698185673115678935411947636084138873397581077308137100415112046669830030830586362544430885118689706133995524331501575741889 : Int) * 1099511627776 < ((2332934600792 : Int)+1) * 681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429715418172237371492663942492406963079613407628822840011021408050464044077123990580986790860529829202027556092293667137373556430660674829408502108741779924088221726670780891135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) + ((q11EdgeS003G009082F00LogK : Rat) * L2.lo))) = N3.frac (2332934600792) 1099511627776 := root129_rdn_cert (2332934600792 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2332934600794 : Int)-1) * 681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 < (1445915551080531764099529290846233764439062934263837063756397758588975725713122012536093193475234383597639314317521792548900121425573048217468362806923120497468302117620564090431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223486979820498326986029663308956857932511955556086302969175877149903893032973934394918729698348079392249344330569692152225552978034532413394366507511039955934235001121675411455 rfl
  have hInt118 : (1445915551080531764099529290846233764439062934263837063756397758588975725713122012536093193475234383597639314317521792548900121425573048217468362806923120497468302117620564090431 : Int) * 1099511627776 ≤ (2332934600794 : Int) * 681459720583065856285278878838918691623346300019422853238782940490041399969648934152501457345722629793268960051746137237807396772006546898487230891388043264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457972740762567529299249215529961833690834344463336550269607063340137506936674999757582727647374550401019615721176445085581843793972014485092864383877003308065764998878324588544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) + ((q11EdgeS003G009082F00LogUp - q11EdgeS003G009082F00LogDown) / q11EdgeS003G009082F00LogDown)) + ((q11EdgeS003G009082F00LogK : Rat) * L2.hi))) = N3.frac (2332934600794) 1099511627776 := root129_rup_cert (2332934600794 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G009082F00LogPositive.lo = N3.frac (291616825099) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G009082F00LogPositive.hi = N3.frac (1166467300397) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2332934600792 : Int) * 137438953472 = (291616825099 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) + ((q11EdgeS003G009082F00LogK : Rat) * L2.lo))) = q11EdgeS003G009082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2332934600794 : Int) * 549755813888 = (1166467300397 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082F00LogY * q11EdgeS003G009082F00LogP6) / ((1 : Rat) - (q11EdgeS003G009082F00LogY ^ 2))))) + ((q11EdgeS003G009082F00LogUp - q11EdgeS003G009082F00LogDown) / q11EdgeS003G009082F00LogDown)) + ((q11EdgeS003G009082F00LogK : Rat) * L2.hi))) = q11EdgeS003G009082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G009082F00LogValue : QI := ⟨((291616825099 : Rat) / 137438953472), ((1166467300397 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082F00LogValue_exact : logI q11EdgeS003G009082F00LogArgument = q11EdgeS003G009082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082F00LogArgument q11EdgeS003G009082F00LogK q11EdgeS003G009082F00LogPositive q11EdgeS003G009082F00LogValue q11EdgeS003G009082F00LogK_exact q11EdgeS003G009082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F00LogArgument = N3.frac (213114778561368352496835121047555372327443641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (213114778561368352496835121047555372327443641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213114778561368352496835121047555372327443640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F00LogPositive.lo = N3.frac (291616825099) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G009082F00LogPositive.hi = N3.frac (1166467300397) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G009082F00LogValue.lo = N3.frac (291616825099) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G009082F00LogValue.hi = N3.frac (1166467300397) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (291616825099 : Int) * 137438953472 = (291616825099 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G009082F00LogPositive.lo = q11EdgeS003G009082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1166467300397 : Int) * 549755813888 = (1166467300397 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G009082F00LogPositive.hi = q11EdgeS003G009082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082F00AtanMagnitude : Rat := ((14550605662259960649621 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082F00AtanReduced : Rat := ((1180954454150000000000 : Rat) / 14550605662259960649621)
def q11EdgeS003G009082F00AtanRatio : Rat := ((1180954454150000000000 : Rat) / 14550605662259960649621)
def q11EdgeS003G009082F00AtanDown : Rat := ((89238426519 : Rat) / 1099511627776)
def q11EdgeS003G009082F00AtanUp : Rat := ((11154803315 : Rat) / 137438953472)
def q11EdgeS003G009082F00AtanIndex : Nat := 0
theorem q11EdgeS003G009082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082F00AtanArgument = q11EdgeS003G009082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082F00AtanArgument = N3.frac (14550605662259960649621) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (14550605662259960649621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14550605662259960649621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082F00AtanMagnitude = N3.frac (14550605662259960649621) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14550605662259960649621 : Int) * 1180954454150000000000 = (14550605662259960649621 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082F00AtanArgument = q11EdgeS003G009082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082F00AtanMagnitude = q11EdgeS003G009082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G009082F00AtanMagnitude = N3.frac (14550605662259960649621) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (14550605662259960649621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13369651208109960649620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (14550605662259960649621 : Int) = (1180954454150000000000 : Int) * 1 * (14550605662259960649621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082F00AtanMagnitude) = N3.frac (1180954454150000000000) (14550605662259960649621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082F00AtanReduced = N3.frac (1180954454150000000000) (14550605662259960649621) := rfl
  have hInt14 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 14550605662259960649621 = (1180954454150000000000 : Int) * 14550605662259960649621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082F00AtanMagnitude) = q11EdgeS003G009082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082F00AtanIndex_exact : atIdx q11EdgeS003G009082F00AtanReduced = q11EdgeS003G009082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G009082F00AtanReduced = N3.frac (1180954454150000000000) (14550605662259960649621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14550605662259960649621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14550605662259960649620 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1180954454150000000000 : Int) * 8 < (1 : Int) * 14550605662259960649621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5102970029059960649620 rfl
  have hBridge13 : q11EdgeS003G009082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082F00AtanIndex]
theorem q11EdgeS003G009082F00AtanRatio_exact : (q11EdgeS003G009082F00AtanReduced - (q11EdgeS003G009082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082F00AtanReduced * ((q11EdgeS003G009082F00AtanIndex : Rat) / 4)) = q11EdgeS003G009082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G009082F00AtanReduced = N3.frac (1180954454150000000000) (14550605662259960649621) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 1 - (0 : Int) * 14550605662259960649621) * (14550605662259960649621 : Int) = (1180954454150000000000 : Int) * 14550605662259960649621 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082F00AtanReduced - ((q11EdgeS003G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1180954454150000000000) (14550605662259960649621) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14550605662259960649621 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082F00AtanReduced * ((q11EdgeS003G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082F00AtanReduced * ((q11EdgeS003G009082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1180954454150000000000 : Int) * 1 * (14550605662259960649621 : Int) = (1180954454150000000000 : Int) * 14550605662259960649621 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F00AtanReduced - ((q11EdgeS003G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F00AtanReduced * ((q11EdgeS003G009082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1180954454150000000000) (14550605662259960649621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082F00AtanRatio = N3.frac (1180954454150000000000) (14550605662259960649621) := rfl
  have hInt35 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14550605662259960649621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1180954454150000000000 : Int) * 14550605662259960649621 = (1180954454150000000000 : Int) * 14550605662259960649621 := rfl
  have hBridge38 : ((q11EdgeS003G009082F00AtanReduced - ((q11EdgeS003G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F00AtanReduced * ((q11EdgeS003G009082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082F00AtanDown_exact : rdn q11EdgeS003G009082F00AtanRatio = q11EdgeS003G009082F00AtanDown := by
  have hBridge1 : q11EdgeS003G009082F00AtanRatio = N3.frac (1180954454150000000000) (14550605662259960649621) := rfl
  have hInt2 : 0 < (14550605662259960649621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89238426519 : Int) * 14550605662259960649621 ≤ (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13253228563364886300701 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 < ((89238426519 : Int)+1) * 14550605662259960649621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297377098895074348919 rfl
  have hBridge5 : (rdn q11EdgeS003G009082F00AtanRatio) = N3.frac (89238426519) 1099511627776 := root129_rdn_cert (89238426519 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89238426519 : Int) * 1099511627776 = (89238426519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082F00AtanRatio) = q11EdgeS003G009082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082F00AtanUp_exact : rup q11EdgeS003G009082F00AtanRatio = q11EdgeS003G009082F00AtanUp := by
  have hBridge1 : q11EdgeS003G009082F00AtanRatio = N3.frac (1180954454150000000000) (14550605662259960649621) := rfl
  have hInt2 : 0 < (14550605662259960649621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89238426520 : Int)-1) * 14550605662259960649621 < (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13253228563364886300700 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 ≤ (89238426520 : Int) * 14550605662259960649621 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1297377098895074348920 rfl
  have hBridge5 : (rup q11EdgeS003G009082F00AtanRatio) = N3.frac (89238426520) 1099511627776 := root129_rup_cert (89238426520 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F00AtanUp = N3.frac (11154803315) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89238426520 : Int) * 137438953472 = (11154803315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082F00AtanRatio) = q11EdgeS003G009082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082F00AtanH0 : Rat := ((90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287 : Rat) / (35 * 2 ^ 400))
def q11EdgeS003G009082F00AtanH1 : Rat := ((74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179 : Rat) / (105 * 2 ^ 320))
def q11EdgeS003G009082F00AtanH2 : Rat := ((12310032677353303847131297713995132616623413154456317027631714066038828807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G009082F00AtanH3 : Rat := ((1454054111782603153001214159991174578978739163925 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G009082F00AtanH4 : Rat := ((1202410231350239841786517 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G009082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F00AtanP1 : Rat := ((7963496767586962457361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G009082F00AtanP2 : Rat := ((63417280767367999552433922630125263743084321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G009082F00AtanP3 : Rat := ((505023310400089906493431794643622038018629181985779217023590136881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G009082F00AtanP4 : Rat := ((4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G009082F00AtanP5 : Rat := ((32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G009082F00AtanP6 : Rat := ((255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G009082F00AtanH6_exact : hsum (-q11EdgeS003G009082F00AtanDown ^ 2) 6 0 = q11EdgeS003G009082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge8 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (-7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082F00AtanH5_exact : hsum (-q11EdgeS003G009082F00AtanDown ^ 2) 5 1 = q11EdgeS003G009082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge8 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (-7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7963496767586962457361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH6)) = q11EdgeS003G009082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F00AtanDown ^ 2) 5 0 q11EdgeS003G009082F00AtanH6 q11EdgeS003G009082F00AtanH5 q11EdgeS003G009082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7b85662c827db36 : q11EdgeS003G009082F00AtanH4 = N3.frac (1202410231350239841786517) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanH4_exact : hsum (-q11EdgeS003G009082F00AtanDown ^ 2) 4 2 = q11EdgeS003G009082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge8 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (-7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F00AtanH4 = N3.frac (1202410231350239841786517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7b85662c827db36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7963496767586962457361 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-723954251598814768851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH5) = N3.frac (-723954251598814768851) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-723954251598814768851 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202410231350239841786517 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH5)) = N3.frac (1202410231350239841786517) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202410231350239841786517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202410231350239841786517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH5)) = q11EdgeS003G009082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F00AtanDown ^ 2) 4 1 q11EdgeS003G009082F00AtanH5 q11EdgeS003G009082F00AtanH4 q11EdgeS003G009082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0f6f75f9425a70bd : q11EdgeS003G009082F00AtanH3 = N3.frac (1454054111782603153001214159991174578978739163925) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanH3_exact : hsum (-q11EdgeS003G009082F00AtanDown ^ 2) 3 3 = q11EdgeS003G009082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge8 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (-7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F00AtanH3 = N3.frac (1454054111782603153001214159991174578978739163925) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f6f75f9425a70bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F00AtanH4 = N3.frac (1202410231350239841786517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7b85662c827db36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7963496767586962457361 : Int) * (1202410231350239841786517 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1063932221185680743210096103586920096741911293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH4) = N3.frac (-1063932221185680743210096103586920096741911293) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1063932221185680743210096103586920096741911293 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1454054111782603153001214159991174578978739163925 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH4)) = N3.frac (1454054111782603153001214159991174578978739163925) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1454054111782603153001214159991174578978739163925 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1454054111782603153001214159991174578978739163925 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH4)) = q11EdgeS003G009082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F00AtanDown ^ 2) 3 2 q11EdgeS003G009082F00AtanH4 q11EdgeS003G009082F00AtanH3 q11EdgeS003G009082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a871150a7b378ba8 : q11EdgeS003G009082F00AtanH2 = N3.frac (12310032677353303847131297713995132616623413154456317027631714066038828807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanH2_exact : hsum (-q11EdgeS003G009082F00AtanDown ^ 2) 2 4 = q11EdgeS003G009082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge8 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (-7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F00AtanH2 = N3.frac (12310032677353303847131297713995132616623413154456317027631714066038828807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a871150a7b378ba8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F00AtanH3 = N3.frac (1454054111782603153001214159991174578978739163925) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f6f75f9425a70bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-7963496767586962457361 : Int) * (1454054111782603153001214159991174578978739163925 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-11579355219077291990356958241059398833794824734603135843905868601901925 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH3) = N3.frac (-11579355219077291990356958241059398833794824734603135843905868601901925) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-11579355219077291990356958241059398833794824734603135843905868601901925 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12310032677353303847131297713995132616623413154456317027631714066038828807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH3)) = N3.frac (12310032677353303847131297713995132616623413154456317027631714066038828807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12310032677353303847131297713995132616623413154456317027631714066038828807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12310032677353303847131297713995132616623413154456317027631714066038828807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH3)) = q11EdgeS003G009082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F00AtanDown ^ 2) 2 3 q11EdgeS003G009082F00AtanH3 q11EdgeS003G009082F00AtanH2 q11EdgeS003G009082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c12911f0a299bf86 : q11EdgeS003G009082F00AtanH1 = N3.frac (74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanH1_exact : hsum (-q11EdgeS003G009082F00AtanDown ^ 2) 1 5 = q11EdgeS003G009082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge8 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (-7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F00AtanH1 = N3.frac (74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c12911f0a299bf86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F00AtanH2 = N3.frac (12310032677353303847131297713995132616623413154456317027631714066038828807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a871150a7b378ba8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-7963496767586962457361 : Int) * (12310032677353303847131297713995132616623413154456317027631714066038828807 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-98030905434992916333892256849619010842836265913464512795739057122037015927309626960799115998327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH2) = N3.frac (-98030905434992916333892256849619010842836265913464512795739057122037015927309626960799115998327) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-98030905434992916333892256849619010842836265913464512795739057122037015927309626960799115998327 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH2)) = N3.frac (74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH2)) = q11EdgeS003G009082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F00AtanDown ^ 2) 1 4 q11EdgeS003G009082F00AtanH2 q11EdgeS003G009082F00AtanH1 q11EdgeS003G009082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_785aa3a4dca73d0e : q11EdgeS003G009082F00AtanH0 = N3.frac (90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanH0_exact : hsum (-q11EdgeS003G009082F00AtanDown ^ 2) 0 6 = q11EdgeS003G009082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge8 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (-7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F00AtanH0 = N3.frac (90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_785aa3a4dca73d0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F00AtanH1 = N3.frac (74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c12911f0a299bf86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-7963496767586962457361 : Int) * (74465453540926874134824082945385466978566149484742453409759239102411579354540490369921275694785179 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-197668466190022763318323774492365899467887844723500316858040640423342310178724067463541617840146799875981121426280750873 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH1) = N3.frac (-197668466190022763318323774492365899467887844723500316858040640423342310178724067463541617840146799875981121426280750873) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-197668466190022763318323774492365899467887844723500316858040640423342310178724067463541617840146799875981121426280750873 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH1)) = N3.frac (90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F00AtanDown ^ 2)) * q11EdgeS003G009082F00AtanH1)) = q11EdgeS003G009082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F00AtanDown ^ 2) 0 5 q11EdgeS003G009082F00AtanH1 q11EdgeS003G009082F00AtanH0 q11EdgeS003G009082F00AtanH1_exact hBridge33
theorem q11EdgeS003G009082F00AtanP0_exact : (q11EdgeS003G009082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_da057ba91bb2de0a : q11EdgeS003G009082F00AtanP1 = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanP1_exact : (q11EdgeS003G009082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G009082F00AtanP1 = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da057ba91bb2de0a
  have hBridge2 : q11EdgeS003G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge10 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7963496767586962457361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F00AtanP0 * (q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7963496767586962457361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7963496767586962457361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F00AtanP0 * (q11EdgeS003G009082F00AtanDown ^ 2)) = q11EdgeS003G009082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00AtanDown ^ 2) 0 q11EdgeS003G009082F00AtanP0 q11EdgeS003G009082F00AtanP1 q11EdgeS003G009082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23006169545fbbdc : q11EdgeS003G009082F00AtanP2 = N3.frac (63417280767367999552433922630125263743084321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanP2_exact : (q11EdgeS003G009082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G009082F00AtanP2 = N3.frac (63417280767367999552433922630125263743084321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23006169545fbbdc
  have hBridge2 : q11EdgeS003G009082F00AtanP1 = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da057ba91bb2de0a
  have hBridge3 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge10 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7963496767586962457361 : Int) * (7963496767586962457361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63417280767367999552433922630125263743084321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F00AtanP1 * (q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (63417280767367999552433922630125263743084321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63417280767367999552433922630125263743084321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63417280767367999552433922630125263743084321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F00AtanP1 * (q11EdgeS003G009082F00AtanDown ^ 2)) = q11EdgeS003G009082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00AtanDown ^ 2) 1 q11EdgeS003G009082F00AtanP1 q11EdgeS003G009082F00AtanP2 q11EdgeS003G009082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d0ebe7d113c4188d : q11EdgeS003G009082F00AtanP3 = N3.frac (505023310400089906493431794643622038018629181985779217023590136881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanP3_exact : (q11EdgeS003G009082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G009082F00AtanP3 = N3.frac (505023310400089906493431794643622038018629181985779217023590136881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0ebe7d113c4188d
  have hBridge2 : q11EdgeS003G009082F00AtanP2 = N3.frac (63417280767367999552433922630125263743084321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23006169545fbbdc
  have hBridge3 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge10 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63417280767367999552433922630125263743084321 : Int) * (7963496767586962457361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (505023310400089906493431794643622038018629181985779217023590136881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F00AtanP2 * (q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (505023310400089906493431794643622038018629181985779217023590136881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505023310400089906493431794643622038018629181985779217023590136881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (505023310400089906493431794643622038018629181985779217023590136881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F00AtanP2 * (q11EdgeS003G009082F00AtanDown ^ 2)) = q11EdgeS003G009082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00AtanDown ^ 2) 2 q11EdgeS003G009082F00AtanP2 q11EdgeS003G009082F00AtanP3 q11EdgeS003G009082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2873dfc9f5f66b09 : q11EdgeS003G009082F00AtanP4 = N3.frac (4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanP4_exact : (q11EdgeS003G009082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G009082F00AtanP4 = N3.frac (4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2873dfc9f5f66b09
  have hBridge2 : q11EdgeS003G009082F00AtanP3 = N3.frac (505023310400089906493431794643622038018629181985779217023590136881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0ebe7d113c4188d
  have hBridge3 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge10 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505023310400089906493431794643622038018629181985779217023590136881 : Int) * (7963496767586962457361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F00AtanP3 * (q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F00AtanP3 * (q11EdgeS003G009082F00AtanDown ^ 2)) = q11EdgeS003G009082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00AtanDown ^ 2) 3 q11EdgeS003G009082F00AtanP3 q11EdgeS003G009082F00AtanP4 q11EdgeS003G009082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f6407c14b539fa23 : q11EdgeS003G009082F00AtanP5 = N3.frac (32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanP5_exact : (q11EdgeS003G009082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G009082F00AtanP5 = N3.frac (32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f6407c14b539fa23
  have hBridge2 : q11EdgeS003G009082F00AtanP4 = N3.frac (4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2873dfc9f5f66b09
  have hBridge3 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge10 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4021751499927183170166800242970209453721373285196716986898149660765499954777154116031041 : Int) * (7963496767586962457361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F00AtanP4 * (q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F00AtanP4 * (q11EdgeS003G009082F00AtanDown ^ 2)) = q11EdgeS003G009082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00AtanDown ^ 2) 4 q11EdgeS003G009082F00AtanP4 q11EdgeS003G009082F00AtanP5 q11EdgeS003G009082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f4fb8394bf43d698 : q11EdgeS003G009082F00AtanP6 = N3.frac (255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanP6_exact : (q11EdgeS003G009082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G009082F00AtanP6 = N3.frac (255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f4fb8394bf43d698
  have hBridge2 : q11EdgeS003G009082F00AtanP5 = N3.frac (32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f6407c14b539fa23
  have hBridge3 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89238426519 : Int) * (89238426519 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7963496767586962457361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F00AtanDown ^ 2) = (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanDown) := pow_two q11EdgeS003G009082F00AtanDown
  have hBridge10 : (q11EdgeS003G009082F00AtanDown ^ 2) = N3.frac (7963496767586962457361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32027205069708141054332671631751944756895198281937395353864038668707595200913379390299670626232242549514942801 : Int) * (7963496767586962457361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F00AtanP5 * (q11EdgeS003G009082F00AtanDown ^ 2)) = N3.frac (255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F00AtanP5 * (q11EdgeS003G009082F00AtanDown ^ 2)) = q11EdgeS003G009082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F00AtanDown ^ 2) 5 q11EdgeS003G009082F00AtanP5 q11EdgeS003G009082F00AtanP6 q11EdgeS003G009082F00AtanP5_exact hBridge19
def q11EdgeS003G009082F00AtanSeries : QI := ⟨((126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Rat) / (455 * 2 ^ 520)), ((126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G009082F00AtanShifted : QI := ⟨((126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Rat) / (455 * 2 ^ 520)), ((126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G009082F00AtanPositive : QI := ⟨((44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743 : Rat) / (8678436279296875 * 2 ^ 520)), ((44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS003G009082F00AtanValue : QI := ⟨((819032787059 : Rat) / 549755813888), ((204758196765 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_aa781d497a51abfa : q11EdgeS003G009082F00AtanSeries.lo = N3.frac (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9f1e8cebeaaaa28 : q11EdgeS003G009082F00AtanSeries.hi = N3.frac (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanSeries_exact : atser q11EdgeS003G009082F00AtanRatio = q11EdgeS003G009082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082F00AtanRatio q11EdgeS003G009082F00AtanDown q11EdgeS003G009082F00AtanUp q11EdgeS003G009082F00AtanH0 q11EdgeS003G009082F00AtanP6 q11EdgeS003G009082F00AtanSeries
    q11EdgeS003G009082F00AtanDown_exact q11EdgeS003G009082F00AtanUp_exact q11EdgeS003G009082F00AtanH0_exact q11EdgeS003G009082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F00AtanDown = N3.frac (89238426519) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082F00AtanUp = N3.frac (11154803315) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G009082F00AtanH0 = N3.frac (90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_785aa3a4dca73d0e
  have hBridge7 : q11EdgeS003G009082F00AtanP6 = N3.frac (255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f4fb8394bf43d698
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89238426519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89238426519 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (89238426519 : Int) * (90181077266851777874638847245613049702071814904299322632215036838499324460410717744574045746964677300380629897619881517287 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (8047617437082213734330468763590505680945830496398284119896395227119300036091501160009220392345051822558564131849686289773902177733953 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanH0) = N3.frac (8047617437082213734330468763590505680945830496398284119896395227119300036091501160009220392345051822558564131849686289773902177733953) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89238426519 : Int) * (255048544047465557909878769658247540974458927644130327729204411772679738754490949274788825871798515531184271249506498912064316408161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22760130756757690037724055810345649927561694670354262032721996030306899398562757158108798976802777942602867842947650018177204942391641410421559 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanP6) = N3.frac (22760130756757690037724055810345649927561694670354262032721996030306899398562757158108798976802777942602867842947650018177204942391641410421559) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22760130756757690037724055810345649927561694670354262032721996030306899398562757158108798976802777942602867842947650018177204942391641410421559 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22760130756757690037724055810345649927561694670354262032721996030306899398562757158108798976802777942602867842947650018177204942391641410421559 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanP6) / (13 : Rat)) = N3.frac (22760130756757690037724055810345649927561694670354262032721996030306899398562757158108798976802777942602867842947650018177204942391641410421559) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((8047617437082213734330468763590505680945830496398284119896395227119300036091501160009220392345051822558564131849686289773902177733953 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22760130756757690037724055810345649927561694670354262032721996030306899398562757158108798976802777942602867842947650018177204942391641410421559 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanH0) - ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanP6) / (13 : Rat))) = N3.frac (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((8047617437082213734330468763590505680945830496398284119896395227119300036091501160009220392345051822558564131849686289773902177733953 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22760130756757690037724055810345649927561694670354262032721996030306899398562757158108798976802777942602867842947650018177204942391641410421559 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (126476642578905553351150461041295214062742872431913922591646803558678035417523329021040457024159685684278563216636582889043234053915619931517920996756926673029 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanH0) + ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanP6) / (13 : Rat))) = N3.frac (126476642578905553351150461041295214062742872431913922591646803558678035417523329021040457024159685684278563216636582889043234053915619931517920996756926673029) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11154803315 : Int) * 1099511627776 - (89238426519 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G009082F00AtanUp - q11EdgeS003G009082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((126476642578905553351150461041295214062742872431913922591646803558678035417523329021040457024159685684278563216636582889043234053915619931517920996756926673029 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanH0) + ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F00AtanUp - q11EdgeS003G009082F00AtanDown)) = N3.frac (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082F00AtanSeries.lo = N3.frac (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa781d497a51abfa
  have hBridge52 : q11EdgeS003G009082F00AtanSeries.hi = N3.frac (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9f1e8cebeaaaa28
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanH0) - ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanP6) / (13 : Rat))) = q11EdgeS003G009082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanH0) + ((q11EdgeS003G009082F00AtanDown * q11EdgeS003G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F00AtanUp - q11EdgeS003G009082F00AtanDown)) = q11EdgeS003G009082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9e4d351ebbf5d85 : q11EdgeS003G009082F00AtanShifted.lo = N3.frac (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0897cb81c5e2d070 : q11EdgeS003G009082F00AtanShifted.hi = N3.frac (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanShifted_exact : atanS q11EdgeS003G009082F00AtanReduced = q11EdgeS003G009082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082F00AtanReduced q11EdgeS003G009082F00AtanRatio q11EdgeS003G009082F00AtanIndex q11EdgeS003G009082F00AtanSeries q11EdgeS003G009082F00AtanShifted
    q11EdgeS003G009082F00AtanIndex_exact q11EdgeS003G009082F00AtanRatio_exact q11EdgeS003G009082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F00AtanSeries.lo = N3.frac (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa781d497a51abfa
  have hBridge5 : q11EdgeS003G009082F00AtanSeries.hi = N3.frac (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9f1e8cebeaaaa28
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082F00AtanSeries.lo) = N3.frac (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082F00AtanSeries.hi) = N3.frac (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082F00AtanShifted.lo = N3.frac (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e4d351ebbf5d85
  have hBridge17 : q11EdgeS003G009082F00AtanShifted.hi = N3.frac (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0897cb81c5e2d070
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082F00AtanSeries.lo) = q11EdgeS003G009082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082F00AtanSeries.hi) = q11EdgeS003G009082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_71bbb9e36e8717d0 : q11EdgeS003G009082F00AtanPositive.lo = N3.frac (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00867bd9a21ab1b8 : q11EdgeS003G009082F00AtanPositive.hi = N3.frac (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F00AtanPositive_exact : atanP q11EdgeS003G009082F00AtanMagnitude = q11EdgeS003G009082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082F00AtanMagnitude q11EdgeS003G009082F00AtanReduced q11EdgeS003G009082F00AtanShifted q11EdgeS003G009082F00AtanPositive
    q11EdgeS003G009082F00AtanReduced_exact q11EdgeS003G009082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F00AtanMagnitude = N3.frac (14550605662259960649621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (14550605662259960649621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13369651208109960649620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082F00AtanShifted.lo = N3.frac (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e4d351ebbf5d85
  have hBridge24 : q11EdgeS003G009082F00AtanShifted.hi = N3.frac (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0897cb81c5e2d070
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (126476642580325948941544237506573840802298763101029534746559365432318951834152873162203450381314424961172452063514304142703474067333048760451997166571288703109 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F00AtanShifted.hi) = N3.frac (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (126476642578903960141997488002992573378836148236418993273019878760335744877801207538082557631158618068350187022180600688294227718414347527171953581858197163899 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F00AtanShifted.lo) = N3.frac (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082F00AtanPositive.lo = N3.frac (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71bbb9e36e8717d0
  have hBridge46 : q11EdgeS003G009082F00AtanPositive.hi = N3.frac (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00867bd9a21ab1b8
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F00AtanShifted.hi) = q11EdgeS003G009082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F00AtanShifted.lo) = q11EdgeS003G009082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082F00AtanValue_exact : atanI q11EdgeS003G009082F00AtanArgument = q11EdgeS003G009082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082F00AtanArgument q11EdgeS003G009082F00AtanMagnitude q11EdgeS003G009082F00AtanPositive q11EdgeS003G009082F00AtanValue
    q11EdgeS003G009082F00AtanMagnitude_exact q11EdgeS003G009082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F00AtanArgument = N3.frac (14550605662259960649621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (14550605662259960649621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14550605662259960649621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F00AtanPositive.lo = N3.frac (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71bbb9e36e8717d0
  have hBridge10 : q11EdgeS003G009082F00AtanPositive.hi = N3.frac (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00867bd9a21ab1b8
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1638065574118 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24790290895923621871128172404274692541972536089975901594376123908859602126324062636191433947653372589314494934124804023425856725117929818735855029839381782627401502522605568 rfl
  have hInt13 : (44378301968655378427066316702134695011544428329470261522491149754366457740529887412832062521732878005590123579369618570561912067612362599507966615421010769756239579312593743 : Int) * 1099511627776 < ((1638065574118 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4997563635931269145991853836856459743198906529015987989921827540815215420958475813246323892512355240758573891435992622758020309449627258049434571223939817372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS003G009082F00AtanPositive.lo) = N3.frac (1638065574118) 1099511627776 := root129_rdn_cert (1638065574118 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1638065574120 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24823703077299841124725115893941838822048095857003802647497202253320370091676196850943341956060713493053641977033726515577661560792253264052851413829269335210893466849509375 rfl
  have hInt17 : (44378301968682500711142157782647310901556302090143128844615315657951819542812943057991678002561556912071135478031920740565725256224852504088984488156277821863989574681191601 : Int) * 1099511627776 ≤ (1638065574120 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4964151454555049892394910347189313463123346761988086936800749196354447455606341598494415884105014337019426848527070130606215473775303812732438187234052264789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS003G009082F00AtanPositive.hi) = N3.frac (1638065574120) 1099511627776 := root129_rup_cert (1638065574120 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082F00AtanValue.lo = N3.frac (819032787059) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G009082F00AtanValue.hi = N3.frac (204758196765) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638065574118 : Int) * 549755813888 = (819032787059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082F00AtanPositive.lo) = q11EdgeS003G009082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638065574120 : Int) * 137438953472 = (204758196765 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082F00AtanPositive.hi) = q11EdgeS003G009082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082F00 : EV := ⟨⟨((575621885141 : Rat) / 1099511627776), ((575621885145 : Rat) / 1099511627776)⟩, ⟨((291616825099 : Rat) / 274877906944), ((1166467300397 : Rat) / 1099511627776)⟩, ⟨((819032787059 : Rat) / 549755813888), ((204758196765 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G009082F00AtU_exact : edge q11EdgeS003G009082F00U q11EdgeS003G009082Y = q11EdgeS003G009082F00 := by
  refine q11Edge082_exact q11EdgeS003G009082F00U q11EdgeS003G009082Y q11EdgeS003G009082F00LogArgument q11EdgeS003G009082F00AtanArgument q11EdgeS003G009082F00LogValue q11EdgeS003G009082F00AtanValue q11EdgeS003G009082F00
    q11EdgeS003G009082F00LogArgument_exact q11EdgeS003G009082F00AtanArgument_exact q11EdgeS003G009082F00LogValue_exact q11EdgeS003G009082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F00U = N3.frac (14550605662259960649621) (5053189428987880645000) := rfl
  have hBridge5 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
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
  have hInt17 : 0 < (5053189428987880645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5053189428987880644999 rfl
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (14550605662259960649621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14550605662259960649621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082F00LogValue.lo = N3.frac (291616825099) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G009082F00LogValue.hi = N3.frac (1166467300397) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (291616825099 : Int) * (274877906944 : Int) = (291616825099 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.lo) = N3.frac (291616825099) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1166467300397 : Int) * (1099511627776 : Int) = (1166467300397 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.hi) = N3.frac (1166467300397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082F00AtanValue.lo = N3.frac (819032787059) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G009082F00AtanValue.hi = N3.frac (204758196765) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((291616825099 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (16738918155 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.lo) - (1 : Rat)) = N3.frac (16738918155) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (277802026726347030408017739776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14550605662259960649621 : Int) * (16738918155 : Int) * (277802026726347030408017739776000 : Int) = (48712279457249810729505310153851 : Int) * 5053189428987880645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.lo) - (1 : Rat))) = N3.frac (48712279457249810729505310153851) (277802026726347030408017739776000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (819032787059 : Int) * (4340656667599172350125277184 : Int) = (1511313153081585201320078125 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082F00AtanValue.lo) = N3.frac (1511313153081585201320078125) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (277802026726347030408017739776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (277802026726347030408017739776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((48712279457249810729505310153851 : Int) * 4340656667599172350125277184 + (1511313153081585201320078125 : Int) * 277802026726347030408017739776000) * (277802026726347030408017739776000 : Int) = (145436321254471263613990310153851 : Int) * 277802026726347030408017739776000 * 4340656667599172350125277184 := rfl
  have hBridge57 : ((q11EdgeS003G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F00AtanValue.lo)) = N3.frac (145436321254471263613990310153851) (277802026726347030408017739776000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1166467300397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (66955672621 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.hi) - (1 : Rat)) = N3.frac (66955672621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14550605662259960649621 : Int) * (66955672621 : Int) * (5556040534526940608160354795520000 : Int) = (974245589159546820252366163726641 : Int) * 5053189428987880645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.hi) - (1 : Rat))) = N3.frac (974245589159546820252366163726641) (5556040534526940608160354795520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1085164166899793087531319296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (204758196765 : Int) * (1085164166899793087531319296 : Int) = (377828288270857610663671875 : Int) * 1010637885797576129 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082F00AtanValue.hi) = N3.frac (377828288270857610663671875) (1085164166899793087531319296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085164166899793087531319296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((974245589159546820252366163726641 : Int) * 1085164166899793087531319296 + (377828288270857610663671875 : Int) * 5556040534526940608160354795520000) * (5556040534526940608160354795520000 : Int) = (2908726425106337786850366163726641 : Int) * 5556040534526940608160354795520000 * 1085164166899793087531319296 := rfl
  have hBridge77 : ((q11EdgeS003G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F00AtanValue.hi)) = N3.frac (2908726425106337786850366163726641) (5556040534526940608160354795520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (277802026726347030408017739776000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (575621885141 : Int) * 277802026726347030408017739776000 ≤ (145436321254471263613990310153851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46622798403664673120714936549376 rfl
  have hInt80 : (145436321254471263613990310153851 : Int) * 1099511627776 < ((575621885141 : Int)+1) * 277802026726347030408017739776000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231179228322682357287302803226623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F00AtanValue.lo))) = N3.frac (575621885141) 1099511627776 := root129_rdn_cert (575621885141 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5556040534526940608160354795520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((575621885145 : Int)-1) * 5556040534526940608160354795520000 < (2908726425106337786850366163726641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2859840789754171579608526451900415 rfl
  have hInt84 : (2908726425106337786850366163726641 : Int) * 1099511627776 ≤ (575621885145 : Int) * 5556040534526940608160354795520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2696199744772769028551828343619584 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F00AtanValue.hi))) = N3.frac (575621885145) 1099511627776 := root129_rup_cert (575621885145 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082F00.g.lo = N3.frac (575621885141) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (575621885141 : Int) * 1099511627776 = (575621885141 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F00AtanValue.lo))) = q11EdgeS003G009082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082F00.g.hi = N3.frac (575621885145) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (575621885145 : Int) * 1099511627776 = (575621885145 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F00AtanValue.hi))) = q11EdgeS003G009082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082F00.l.lo = N3.frac (291616825099) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (291616825099 : Int) * 274877906944 = (291616825099 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.lo) = q11EdgeS003G009082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082F00.l.hi = N3.frac (1166467300397) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1166467300397 : Int) * 1099511627776 = (1166467300397 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F00LogValue.hi) = q11EdgeS003G009082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082F00.a.lo = N3.frac (819032787059) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (819032787059 : Int) * 549755813888 = (819032787059 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G009082F00AtanValue.lo = q11EdgeS003G009082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082F00.a.hi = N3.frac (204758196765) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204758196765 : Int) * 137438953472 = (204758196765 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G009082F00AtanValue.hi = q11EdgeS003G009082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082F00_exact : edge (q11EdgeS003G009082X + frequencyEdge 0) q11EdgeS003G009082Y = q11EdgeS003G009082F00 := by
  rw [q11EdgeS003G009082F00U_exact]
  exact q11EdgeS003G009082F00AtU_exact

end Li2Lean.P0.Q11Data
end
