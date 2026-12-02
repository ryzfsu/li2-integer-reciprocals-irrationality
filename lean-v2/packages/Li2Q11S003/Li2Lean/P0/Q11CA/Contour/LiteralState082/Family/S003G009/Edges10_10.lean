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
def q11EdgeS003G009082F01U : Rat := ((19603795091247841294621 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082F01LogArgument : Rat := ((385703435402409682642960414318341413323533641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082F01AtanArgument : Rat := ((19603795091247841294621 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082F01U_exact : q11EdgeS003G009082X + frequencyEdge 1 = q11EdgeS003G009082F01U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 2 + (3 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (19603795091247841294621 : Int) * 5053189428987880645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G009082X + frequencyEdge 1) = N3.frac (19603795091247841294621) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082F01U = N3.frac (19603795091247841294621) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19603795091247841294621 : Int) * 5053189428987880645000 = (19603795091247841294621 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X + frequencyEdge 1) = q11EdgeS003G009082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082F01LogArgument_exact : q11EdgeS003G009082F01U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082F01LogArgument := by
  have hBridge1 : q11EdgeS003G009082F01U = N3.frac (19603795091247841294621) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19603795091247841294621 : Int) * (19603795091247841294621 : Int) * (25534723405234863247855550288765616025000000 : Int) = (384308781979632958190737914318341413323533641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082F01U * q11EdgeS003G009082F01U) = N3.frac (384308781979632958190737914318341413323533641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01U ^ 2) = (q11EdgeS003G009082F01U * q11EdgeS003G009082F01U) := pow_two q11EdgeS003G009082F01U
  have hBridge8 : (q11EdgeS003G009082F01U ^ 2) = N3.frac (384308781979632958190737914318341413323533641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((384308781979632958190737914318341413323533641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (385703435402409682642960414318341413323533641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082F01U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (385703435402409682642960414318341413323533641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082F01LogArgument = N3.frac (385703435402409682642960414318341413323533641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385703435402409682642960414318341413323533641 : Int) * 25534723405234863247855550288765616025000000 = (385703435402409682642960414318341413323533641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082F01U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082F01AtanArgument_exact : q11EdgeS003G009082F01U / q11EdgeS003G009082Y = q11EdgeS003G009082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G009082F01U = N3.frac (19603795091247841294621) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19603795091247841294621 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (19603795091247841294621 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082F01U / q11EdgeS003G009082Y) = N3.frac (19603795091247841294621) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082F01AtanArgument = N3.frac (19603795091247841294621) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19603795091247841294621 : Int) * 1180954454150000000000 = (19603795091247841294621 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082F01U / q11EdgeS003G009082Y) = q11EdgeS003G009082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082F01LogK : Int := 4
def q11EdgeS003G009082F01LogDown : Rat := ((259502891763 : Rat) / 274877906944)
def q11EdgeS003G009082F01LogUp : Rat := ((1038011567053 : Rat) / 1099511627776)
def q11EdgeS003G009082F01LogY : Rat := ((-15375015181 : Rat) / 534380798707)
theorem q11EdgeS003G009082F01LogK_exact : logRed q11EdgeS003G009082F01LogArgument = q11EdgeS003G009082F01LogK := by
  have hBridge1 : q11EdgeS003G009082F01LogArgument = N3.frac (385703435402409682642960414318341413323533641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5847294288194974273046827320326441489331961 : Int) * 385703435402409682642960414318341413323533641 + (-88323709600211562283181417842255985865037000 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082F01LogArgument.num = (385703435402409682642960414318341413323533641 : Int) ∧ q11EdgeS003G009082F01LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (5847294288194974273046827320326441489331961) (-88323709600211562283181417842255985865037000) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 385703435402409682642960414318341413323533641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (385703435402409682642960414318341413323533641 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 385703435402409682642960414318341413323533641 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (408555574483757811965688804620249856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385703435402409682642960414318341413323533641 : Int) * 1 * (408555574483757811965688804620249856400000000 : Int) = (385703435402409682642960414318341413323533641 : Int) * 25534723405234863247855550288765616025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082F01LogArgument / pow2z (4 : Int)) = N3.frac (385703435402409682642960414318341413323533641) (408555574483757811965688804620249856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (408555574483757811965688804620249856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408555574483757811965688804620249856399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (385703435402409682642960414318341413323533641 : Int) * 3 ≤ (4 : Int) * 408555574483757811965688804620249856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477111991727802199933873975525975185629399077 rfl
  have hBridge42 : (q11EdgeS003G009082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (408555574483757811965688804620249856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408555574483757811965688804620249856399999999 rfl
  have hInt45 : (2 : Int) * 408555574483757811965688804620249856400000000 ≤ (385703435402409682642960414318341413323533641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339999157239713423997503633714524527170600923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G009082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 385703435402409682642960414318341413323533641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G009082F01LogDown_exact : rdn (q11EdgeS003G009082F01LogArgument / pow2z q11EdgeS003G009082F01LogK) = q11EdgeS003G009082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogArgument = N3.frac (385703435402409682642960414318341413323533641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408555574483757811965688804620249856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385703435402409682642960414318341413323533641 : Int) * 1 * (408555574483757811965688804620249856400000000 : Int) = (385703435402409682642960414318341413323533641 : Int) * 25534723405234863247855550288765616025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F01LogArgument / pow2z q11EdgeS003G009082F01LogK) = N3.frac (385703435402409682642960414318341413323533641) (408555574483757811965688804620249856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (408555574483757811965688804620249856400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1038011567052 : Int) * 408555574483757811965688804620249856400000000 ≤ (385703435402409682642960414318341413323533641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383183435433586434252733602328916411406012416 rfl
  have hInt18 : (385703435402409682642960414318341413323533641 : Int) * 1099511627776 < ((1038011567052 : Int)+1) * 408555574483757811965688804620249856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25372139050171377712955202291333444993987583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082F01LogArgument / pow2z q11EdgeS003G009082F01LogK)) = N3.frac (1038011567052) 1099511627776 := root129_rdn_cert (1038011567052 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F01LogDown = N3.frac (259502891763) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038011567052 : Int) * 274877906944 = (259502891763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082F01LogArgument / pow2z q11EdgeS003G009082F01LogK)) = q11EdgeS003G009082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F01LogUp_exact : rup (q11EdgeS003G009082F01LogArgument / pow2z q11EdgeS003G009082F01LogK) = q11EdgeS003G009082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G009082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogArgument = N3.frac (385703435402409682642960414318341413323533641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (408555574483757811965688804620249856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385703435402409682642960414318341413323533641 : Int) * 1 * (408555574483757811965688804620249856400000000 : Int) = (385703435402409682642960414318341413323533641 : Int) * 25534723405234863247855550288765616025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F01LogArgument / pow2z q11EdgeS003G009082F01LogK) = N3.frac (385703435402409682642960414318341413323533641) (408555574483757811965688804620249856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (408555574483757811965688804620249856400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1038011567053 : Int)-1) * 408555574483757811965688804620249856400000000 < (385703435402409682642960414318341413323533641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383183435433586434252733602328916411406012415 rfl
  have hInt18 : (385703435402409682642960414318341413323533641 : Int) * 1099511627776 ≤ (1038011567053 : Int) * 408555574483757811965688804620249856400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25372139050171377712955202291333444993987584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082F01LogArgument / pow2z q11EdgeS003G009082F01LogK)) = N3.frac (1038011567053) 1099511627776 := root129_rup_cert (1038011567053 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F01LogUp = N3.frac (1038011567053) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038011567053 : Int) * 1099511627776 = (1038011567053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082F01LogArgument / pow2z q11EdgeS003G009082F01LogK)) = q11EdgeS003G009082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F01LogY_exact : logCoordinate q11EdgeS003G009082F01LogDown = q11EdgeS003G009082F01LogY := by
  have hBridge1 : q11EdgeS003G009082F01LogDown = N3.frac (259502891763) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((259502891763 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-15375015181 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082F01LogDown - (1 : Rat)) = N3.frac (-15375015181) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((259502891763 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (534380798707 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082F01LogDown + (1 : Rat)) = N3.frac (534380798707) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15375015181 : Int) * 274877906944 * (534380798707 : Int) = (-15375015181 : Int) * 274877906944 * (534380798707 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082F01LogDown - (1 : Rat)) / (q11EdgeS003G009082F01LogDown + (1 : Rat))) = N3.frac (-15375015181) (534380798707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082F01LogDown = ((q11EdgeS003G009082F01LogDown - (1 : Rat)) / (q11EdgeS003G009082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082F01LogDown = N3.frac (-15375015181) (534380798707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt23 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15375015181 : Int) * 534380798707 = (-15375015181 : Int) * 534380798707 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082F01LogDown = q11EdgeS003G009082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082F01LogH0 : Rat := ((940228750045103097284229397847205340688030581650892148466988514340351225660883219263170366110946483619638495568746568916 : Rat) / 939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255)
def q11EdgeS003G009082F01LogH1 : Rat := ((1097757678440708438137105934676113770628364100617145845436156878233533884645859442330737165788901 : Rat) / 3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495)
def q11EdgeS003G009082F01LogH2 : Rat := ((2306732035083909522313582914942818836732021802209516306554024875837730976 : Rat) / 11526840065586885945008079371058137897280676504260963257621509022746659255)
def q11EdgeS003G009082F01LogH3 : Rat := ((1154038382795034728091168411238281601644209582825 : Rat) / 8073067311726233737880149876127250805591651201299)
def q11EdgeS003G009082F01LogH4 : Rat := ((3143318738120387605755188 : Rat) / 28270720964646394034313051)
def q11EdgeS003G009082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F01LogP1 : Rat := ((236391091815980462761 : Rat) / 285562838026731252871849)
def q11EdgeS003G009082F01LogP2 : Rat := ((55880748289951305319339440109655707743121 : Rat) / 81546134461881148867476261375022735410016678801)
def q11EdgeS003G009082F01LogP3 : Rat := ((13209711099755572250378179167481269611289029923627844494417081 : Rat) / 23286545587044214030319352264763914944001366675274673247720220247973049)
def q11EdgeS003G009082F01LogP4 : Rat := ((3122658029444895733713893014846325839815695800197462064818222225124766835322820641 : Rat) / 6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601)
def q11EdgeS003G009082F01LogP5 : Rat := ((738168540948416970784671036382059214044673971206199490929821559305806791925221271772249998466982649801 : Rat) / 1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249)
def q11EdgeS003G009082F01LogP6 : Rat := ((174496467339005570085404970017717359986809147467013101176751372800619288315919878840248572110399856411799366054977984560561 : Rat) / 542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401)
theorem q11EdgeS003G009082F01LogH6_exact : hsum (q11EdgeS003G009082F01LogY ^ 2) 6 0 = q11EdgeS003G009082F01LogH6 := by
  have hBridge1 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt2 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge6 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge8 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082F01LogH5_exact : hsum (q11EdgeS003G009082F01LogY ^ 2) 5 1 = q11EdgeS003G009082F01LogH5 := by
  have hBridge1 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt2 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge6 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge8 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (236391091815980462761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 285562838026731252871849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH6)) = q11EdgeS003G009082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 5 0 q11EdgeS003G009082F01LogH6 q11EdgeS003G009082F01LogH5 q11EdgeS003G009082F01LogH6_exact hBridge32
theorem q11EdgeS003G009082F01LogH4_exact : hsum (q11EdgeS003G009082F01LogY ^ 2) 4 2 = q11EdgeS003G009082F01LogH4 := by
  have hBridge1 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt2 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge6 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge8 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogH4 = N3.frac (3143318738120387605755188) (28270720964646394034313051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3141191218294043781590339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (236391091815980462761 : Int) * (1 : Int) * (3141191218294043781590339 : Int) = (236391091815980462761 : Int) * 285562838026731252871849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH5) = N3.frac (236391091815980462761) (3141191218294043781590339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3141191218294043781590339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28270720964646394034313051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3141191218294043781590339 + (236391091815980462761 : Int) * 9) * (28270720964646394034313051 : Int) = (3143318738120387605755188 : Int) * 9 * 3141191218294043781590339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH5)) = N3.frac (3143318738120387605755188) (28270720964646394034313051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28270720964646394034313051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28270720964646394034313051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3143318738120387605755188 : Int) * 28270720964646394034313051 = (3143318738120387605755188 : Int) * 28270720964646394034313051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH5)) = q11EdgeS003G009082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 4 1 q11EdgeS003G009082F01LogH5 q11EdgeS003G009082F01LogH4 q11EdgeS003G009082F01LogH5_exact hBridge32
theorem q11EdgeS003G009082F01LogH3_exact : hsum (q11EdgeS003G009082F01LogY ^ 2) 3 3 = q11EdgeS003G009082F01LogH3 := by
  have hBridge1 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt2 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge6 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge8 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogH3 = N3.frac (1154038382795034728091168411238281601644209582825) (8073067311726233737880149876127250805591651201299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F01LogH4 = N3.frac (3143318738120387605755188) (28270720964646394034313051) := rfl
  have hInt19 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28270720964646394034313051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8073067311726233737880149876127250805591651201299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (236391091815980462761 : Int) * (3143318738120387605755188 : Int) * (8073067311726233737880149876127250805591651201299 : Int) = (743052548429908394004143220102915131116554068 : Int) * 285562838026731252871849 * 28270720964646394034313051 := rfl
  have hBridge23 : ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH4) = N3.frac (743052548429908394004143220102915131116554068) (8073067311726233737880149876127250805591651201299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8073067311726233737880149876127250805591651201299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8073067311726233737880149876127250805591651201299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8073067311726233737880149876127250805591651201299 + (743052548429908394004143220102915131116554068 : Int) * 7) * (8073067311726233737880149876127250805591651201299 : Int) = (1154038382795034728091168411238281601644209582825 : Int) * 7 * 8073067311726233737880149876127250805591651201299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH4)) = N3.frac (1154038382795034728091168411238281601644209582825) (8073067311726233737880149876127250805591651201299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8073067311726233737880149876127250805591651201299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8073067311726233737880149876127250805591651201299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1154038382795034728091168411238281601644209582825 : Int) * 8073067311726233737880149876127250805591651201299 = (1154038382795034728091168411238281601644209582825 : Int) * 8073067311726233737880149876127250805591651201299 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH4)) = q11EdgeS003G009082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 3 2 q11EdgeS003G009082F01LogH4 q11EdgeS003G009082F01LogH3 q11EdgeS003G009082F01LogH4_exact hBridge32
theorem q11EdgeS003G009082F01LogH2_exact : hsum (q11EdgeS003G009082F01LogY ^ 2) 2 4 = q11EdgeS003G009082F01LogH2 := by
  have hBridge1 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt2 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge6 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge8 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogH2 = N3.frac (2306732035083909522313582914942818836732021802209516306554024875837730976) (11526840065586885945008079371058137897280676504260963257621509022746659255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F01LogH3 = N3.frac (1154038382795034728091168411238281601644209582825) (8073067311726233737880149876127250805591651201299) := rfl
  have hInt19 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8073067311726233737880149876127250805591651201299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2305368013117377189001615874211627579456135300852192651524301804549331851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (236391091815980462761 : Int) * (1154038382795034728091168411238281601644209582825 : Int) * (2305368013117377189001615874211627579456135300852192651524301804549331851 : Int) = (272804393306466662393408146238251455177300271464731005944614257679825 : Int) * 285562838026731252871849 * 8073067311726233737880149876127250805591651201299 := rfl
  have hBridge23 : ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH3) = N3.frac (272804393306466662393408146238251455177300271464731005944614257679825) (2305368013117377189001615874211627579456135300852192651524301804549331851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2305368013117377189001615874211627579456135300852192651524301804549331851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11526840065586885945008079371058137897280676504260963257621509022746659255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2305368013117377189001615874211627579456135300852192651524301804549331851 + (272804393306466662393408146238251455177300271464731005944614257679825 : Int) * 5) * (11526840065586885945008079371058137897280676504260963257621509022746659255 : Int) = (2306732035083909522313582914942818836732021802209516306554024875837730976 : Int) * 5 * 2305368013117377189001615874211627579456135300852192651524301804549331851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH3)) = N3.frac (2306732035083909522313582914942818836732021802209516306554024875837730976) (11526840065586885945008079371058137897280676504260963257621509022746659255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11526840065586885945008079371058137897280676504260963257621509022746659255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11526840065586885945008079371058137897280676504260963257621509022746659255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2306732035083909522313582914942818836732021802209516306554024875837730976 : Int) * 11526840065586885945008079371058137897280676504260963257621509022746659255 = (2306732035083909522313582914942818836732021802209516306554024875837730976 : Int) * 11526840065586885945008079371058137897280676504260963257621509022746659255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH3)) = q11EdgeS003G009082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 2 3 q11EdgeS003G009082F01LogH3 q11EdgeS003G009082F01LogH2 q11EdgeS003G009082F01LogH3_exact hBridge32
theorem q11EdgeS003G009082F01LogH1_exact : hsum (q11EdgeS003G009082F01LogY ^ 2) 1 5 = q11EdgeS003G009082F01LogH1 := by
  have hBridge1 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt2 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge6 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge8 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogH1 = N3.frac (1097757678440708438137105934676113770628364100617145845436156878233533884645859442330737165788901) (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F01LogH2 = N3.frac (2306732035083909522313582914942818836732021802209516306554024875837730976) (11526840065586885945008079371058137897280676504260963257621509022746659255) := rfl
  have hInt19 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11526840065586885945008079371058137897280676504260963257621509022746659255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (236391091815980462761 : Int) * (2306732035083909522313582914942818836732021802209516306554024875837730976 : Int) * (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 : Int) = (545290904300383921978388488864784989721418124710476625402658718940349519814312105340704184736 : Int) * 285562838026731252871849 * 11526840065586885945008079371058137897280676504260963257621509022746659255 := rfl
  have hBridge23 : ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH2) = N3.frac (545290904300383921978388488864784989721418124710476625402658718940349519814312105340704184736) (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 + (545290904300383921978388488864784989721418124710476625402658718940349519814312105340704184736 : Int) * 3) * (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 : Int) = (1097757678440708438137105934676113770628364100617145845436156878233533884645859442330737165788901 : Int) * 3 * 3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH2)) = N3.frac (1097757678440708438137105934676113770628364100617145845436156878233533884645859442330737165788901) (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1097757678440708438137105934676113770628364100617145845436156878233533884645859442330737165788901 : Int) * 3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 = (1097757678440708438137105934676113770628364100617145845436156878233533884645859442330737165788901 : Int) * 3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH2)) = q11EdgeS003G009082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 1 4 q11EdgeS003G009082F01LogH2 q11EdgeS003G009082F01LogH1 q11EdgeS003G009082F01LogH2_exact hBridge32
theorem q11EdgeS003G009082F01LogH0_exact : hsum (q11EdgeS003G009082F01LogY ^ 2) 0 6 = q11EdgeS003G009082F01LogH0 := by
  have hBridge1 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt2 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge6 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge8 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F01LogH0 = N3.frac (940228750045103097284229397847205340688030581650892148466988514340351225660883219263170366110946483619638495568746568916) (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F01LogH1 = N3.frac (1097757678440708438137105934676113770628364100617145845436156878233533884645859442330737165788901) (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495) := rfl
  have hInt19 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (236391091815980462761 : Int) * (1097757678440708438137105934676113770628364100617145845436156878233533884645859442330737165788901 : Int) * (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 : Int) = (259500136155975064957626783732454507221257496500538028282748727942803097159294969626916921810682488035680015617615661 : Int) * 285562838026731252871849 * 3291637162609224162645382638561746956915928047477306106432262658543780605378135390676189384812495 := rfl
  have hBridge23 : ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH1) = N3.frac (259500136155975064957626783732454507221257496500538028282748727942803097159294969626916921810682488035680015617615661) (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 + (259500136155975064957626783732454507221257496500538028282748727942803097159294969626916921810682488035680015617615661 : Int) * 1) * (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 : Int) = (940228750045103097284229397847205340688030581650892148466988514340351225660883219263170366110946483619638495568746568916 : Int) * 1 * 939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH1)) = N3.frac (940228750045103097284229397847205340688030581650892148466988514340351225660883219263170366110946483619638495568746568916) (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (940228750045103097284229397847205340688030581650892148466988514340351225660883219263170366110946483619638495568746568916 : Int) * 939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 = (940228750045103097284229397847205340688030581650892148466988514340351225660883219263170366110946483619638495568746568916 : Int) * 939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F01LogY ^ 2) * q11EdgeS003G009082F01LogH1)) = q11EdgeS003G009082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 0 5 q11EdgeS003G009082F01LogH1 q11EdgeS003G009082F01LogH0 q11EdgeS003G009082F01LogH1_exact hBridge32
theorem q11EdgeS003G009082F01LogP0_exact : (q11EdgeS003G009082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F01LogP0 := by
  have hBridge1 : q11EdgeS003G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082F01LogP1_exact : (q11EdgeS003G009082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F01LogP1 := by
  have hBridge1 : q11EdgeS003G009082F01LogP1 = N3.frac (236391091815980462761) (285562838026731252871849) := rfl
  have hBridge2 : q11EdgeS003G009082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt4 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge8 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge10 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (236391091815980462761 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 1 * 285562838026731252871849 := rfl
  have hBridge15 : (q11EdgeS003G009082F01LogP0 * (q11EdgeS003G009082F01LogY ^ 2)) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236391091815980462761 : Int) * 285562838026731252871849 = (236391091815980462761 : Int) * 285562838026731252871849 := rfl
  have hBridge19 : (q11EdgeS003G009082F01LogP0 * (q11EdgeS003G009082F01LogY ^ 2)) = q11EdgeS003G009082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 0 q11EdgeS003G009082F01LogP0 q11EdgeS003G009082F01LogP1 q11EdgeS003G009082F01LogP0_exact hBridge19
theorem q11EdgeS003G009082F01LogP2_exact : (q11EdgeS003G009082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F01LogP2 := by
  have hBridge1 : q11EdgeS003G009082F01LogP2 = N3.frac (55880748289951305319339440109655707743121) (81546134461881148867476261375022735410016678801) := rfl
  have hBridge2 : q11EdgeS003G009082F01LogP1 = N3.frac (236391091815980462761) (285562838026731252871849) := rfl
  have hBridge3 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt4 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge8 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge10 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge9.trans hBridge8
  have hInt11 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81546134461881148867476261375022735410016678801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236391091815980462761 : Int) * (236391091815980462761 : Int) * (81546134461881148867476261375022735410016678801 : Int) = (55880748289951305319339440109655707743121 : Int) * 285562838026731252871849 * 285562838026731252871849 := rfl
  have hBridge15 : (q11EdgeS003G009082F01LogP1 * (q11EdgeS003G009082F01LogY ^ 2)) = N3.frac (55880748289951305319339440109655707743121) (81546134461881148867476261375022735410016678801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81546134461881148867476261375022735410016678801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81546134461881148867476261375022735410016678801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55880748289951305319339440109655707743121 : Int) * 81546134461881148867476261375022735410016678801 = (55880748289951305319339440109655707743121 : Int) * 81546134461881148867476261375022735410016678801 := rfl
  have hBridge19 : (q11EdgeS003G009082F01LogP1 * (q11EdgeS003G009082F01LogY ^ 2)) = q11EdgeS003G009082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 1 q11EdgeS003G009082F01LogP1 q11EdgeS003G009082F01LogP2 q11EdgeS003G009082F01LogP1_exact hBridge19
theorem q11EdgeS003G009082F01LogP3_exact : (q11EdgeS003G009082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F01LogP3 := by
  have hBridge1 : q11EdgeS003G009082F01LogP3 = N3.frac (13209711099755572250378179167481269611289029923627844494417081) (23286545587044214030319352264763914944001366675274673247720220247973049) := rfl
  have hBridge2 : q11EdgeS003G009082F01LogP2 = N3.frac (55880748289951305319339440109655707743121) (81546134461881148867476261375022735410016678801) := rfl
  have hBridge3 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt4 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge8 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge10 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge9.trans hBridge8
  have hInt11 : (81546134461881148867476261375022735410016678801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23286545587044214030319352264763914944001366675274673247720220247973049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55880748289951305319339440109655707743121 : Int) * (236391091815980462761 : Int) * (23286545587044214030319352264763914944001366675274673247720220247973049 : Int) = (13209711099755572250378179167481269611289029923627844494417081 : Int) * 81546134461881148867476261375022735410016678801 * 285562838026731252871849 := rfl
  have hBridge15 : (q11EdgeS003G009082F01LogP2 * (q11EdgeS003G009082F01LogY ^ 2)) = N3.frac (13209711099755572250378179167481269611289029923627844494417081) (23286545587044214030319352264763914944001366675274673247720220247973049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23286545587044214030319352264763914944001366675274673247720220247973049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23286545587044214030319352264763914944001366675274673247720220247973049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13209711099755572250378179167481269611289029923627844494417081 : Int) * 23286545587044214030319352264763914944001366675274673247720220247973049 = (13209711099755572250378179167481269611289029923627844494417081 : Int) * 23286545587044214030319352264763914944001366675274673247720220247973049 := rfl
  have hBridge19 : (q11EdgeS003G009082F01LogP2 * (q11EdgeS003G009082F01LogY ^ 2)) = q11EdgeS003G009082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 2 q11EdgeS003G009082F01LogP2 q11EdgeS003G009082F01LogP3 q11EdgeS003G009082F01LogP2_exact hBridge19
theorem q11EdgeS003G009082F01LogP4_exact : (q11EdgeS003G009082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F01LogP4 := by
  have hBridge1 : q11EdgeS003G009082F01LogP4 = N3.frac (3122658029444895733713893014846325839815695800197462064818222225124766835322820641) (6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601) := rfl
  have hBridge2 : q11EdgeS003G009082F01LogP3 = N3.frac (13209711099755572250378179167481269611289029923627844494417081) (23286545587044214030319352264763914944001366675274673247720220247973049) := rfl
  have hBridge3 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt4 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge8 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge10 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge9.trans hBridge8
  have hInt11 : (23286545587044214030319352264763914944001366675274673247720220247973049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13209711099755572250378179167481269611289029923627844494417081 : Int) * (236391091815980462761 : Int) * (6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601 : Int) = (3122658029444895733713893014846325839815695800197462064818222225124766835322820641 : Int) * 23286545587044214030319352264763914944001366675274673247720220247973049 * 285562838026731252871849 := rfl
  have hBridge15 : (q11EdgeS003G009082F01LogP3 * (q11EdgeS003G009082F01LogY ^ 2)) = N3.frac (3122658029444895733713893014846325839815695800197462064818222225124766835322820641) (6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3122658029444895733713893014846325839815695800197462064818222225124766835322820641 : Int) * 6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601 = (3122658029444895733713893014846325839815695800197462064818222225124766835322820641 : Int) * 6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601 := rfl
  have hBridge19 : (q11EdgeS003G009082F01LogP3 * (q11EdgeS003G009082F01LogY ^ 2)) = q11EdgeS003G009082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 3 q11EdgeS003G009082F01LogP3 q11EdgeS003G009082F01LogP4 q11EdgeS003G009082F01LogP3_exact hBridge19
theorem q11EdgeS003G009082F01LogP5_exact : (q11EdgeS003G009082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F01LogP5 := by
  have hBridge1 : q11EdgeS003G009082F01LogP5 = N3.frac (738168540948416970784671036382059214044673971206199490929821559305806791925221271772249998466982649801) (1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249) := rfl
  have hBridge2 : q11EdgeS003G009082F01LogP4 = N3.frac (3122658029444895733713893014846325839815695800197462064818222225124766835322820641) (6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601) := rfl
  have hBridge3 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt4 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge8 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge10 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge9.trans hBridge8
  have hInt11 : (6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3122658029444895733713893014846325839815695800197462064818222225124766835322820641 : Int) * (236391091815980462761 : Int) * (1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249 : Int) = (738168540948416970784671036382059214044673971206199490929821559305806791925221271772249998466982649801 : Int) * 6649772045675200328576530582953024155385713227226881023095480118270263849248758365002402797601 * 285562838026731252871849 := rfl
  have hBridge15 : (q11EdgeS003G009082F01LogP4 * (q11EdgeS003G009082F01LogY ^ 2)) = N3.frac (738168540948416970784671036382059214044673971206199490929821559305806791925221271772249998466982649801) (1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (738168540948416970784671036382059214044673971206199490929821559305806791925221271772249998466982649801 : Int) * 1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249 = (738168540948416970784671036382059214044673971206199490929821559305806791925221271772249998466982649801 : Int) * 1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249 := rfl
  have hBridge19 : (q11EdgeS003G009082F01LogP4 * (q11EdgeS003G009082F01LogY ^ 2)) = q11EdgeS003G009082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 4 q11EdgeS003G009082F01LogP4 q11EdgeS003G009082F01LogP5 q11EdgeS003G009082F01LogP4_exact hBridge19
theorem q11EdgeS003G009082F01LogP6_exact : (q11EdgeS003G009082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F01LogP6 := by
  have hBridge1 : q11EdgeS003G009082F01LogP6 = N3.frac (174496467339005570085404970017717359986809147467013101176751372800619288315919878840248572110399856411799366054977984560561) (542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401) := rfl
  have hBridge2 : q11EdgeS003G009082F01LogP5 = N3.frac (738168540948416970784671036382059214044673971206199490929821559305806791925221271772249998466982649801) (1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249) := rfl
  have hBridge3 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hInt4 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge8 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge10 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge9.trans hBridge8
  have hInt11 : (1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (738168540948416970784671036382059214044673971206199490929821559305806791925221271772249998466982649801 : Int) * (236391091815980462761 : Int) * (542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401 : Int) = (174496467339005570085404970017717359986809147467013101176751372800619288315919878840248572110399856411799366054977984560561 : Int) * 1898927777593832570139942971845399770062241058897760829169102556792744288007523079380895856947749093195157203137634249 * 285562838026731252871849 := rfl
  have hBridge15 : (q11EdgeS003G009082F01LogP5 * (q11EdgeS003G009082F01LogY ^ 2)) = N3.frac (174496467339005570085404970017717359986809147467013101176751372800619288315919878840248572110399856411799366054977984560561) (542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174496467339005570085404970017717359986809147467013101176751372800619288315919878840248572110399856411799366054977984560561 : Int) * 542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401 = (174496467339005570085404970017717359986809147467013101176751372800619288315919878840248572110399856411799366054977984560561 : Int) * 542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401 := rfl
  have hBridge19 : (q11EdgeS003G009082F01LogP5 * (q11EdgeS003G009082F01LogY ^ 2)) = q11EdgeS003G009082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01LogY ^ 2) 5 q11EdgeS003G009082F01LogP5 q11EdgeS003G009082F01LogP6 q11EdgeS003G009082F01LogP5_exact hBridge19
def q11EdgeS003G009082F01LogPositive : QI := ⟨((2985206553435 : Rat) / 1099511627776), ((2985206553437 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082F01LogPositive_exact : logPos q11EdgeS003G009082F01LogArgument q11EdgeS003G009082F01LogK = q11EdgeS003G009082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082F01LogArgument q11EdgeS003G009082F01LogK q11EdgeS003G009082F01LogDown q11EdgeS003G009082F01LogUp q11EdgeS003G009082F01LogY q11EdgeS003G009082F01LogH0 q11EdgeS003G009082F01LogP6 q11EdgeS003G009082F01LogPositive
    q11EdgeS003G009082F01LogDown_exact q11EdgeS003G009082F01LogUp_exact q11EdgeS003G009082F01LogY_exact q11EdgeS003G009082F01LogH0_exact q11EdgeS003G009082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F01LogDown = N3.frac (259502891763) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G009082F01LogUp = N3.frac (1038011567053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082F01LogY = N3.frac (-15375015181) (534380798707) := rfl
  have hBridge7 : q11EdgeS003G009082F01LogH0 = N3.frac (940228750045103097284229397847205340688030581650892148466988514340351225660883219263170366110946483619638495568746568916) (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255) := rfl
  have hBridge8 : q11EdgeS003G009082F01LogP6 = N3.frac (174496467339005570085404970017717359986809147467013101176751372800619288315919878840248572110399856411799366054977984560561) (542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (259502891763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259502891762 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (534380798707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534380798706 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15375015181 : Int) * 1 < (0 : Int) * 534380798707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375015180 rfl
  have hBridge16 : q11EdgeS003G009082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082F01LogY) = N3.frac (15375015181) (534380798707) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15375015181) (534380798707))
  have hInt18 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15375015181 : Int) * (940228750045103097284229397847205340688030581650892148466988514340351225660883219263170366110946483619638495568746568916 : Int) * (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 : Int) = (-14456031305556114555455146863787270831502747177874726824873654285335536295408036254039396013145130115930509699101479726225162713796 : Int) * 534380798707 * 939969249908947122219271771063472886180809324154391610438705765612408422563723924293543449189135801131602815553128953255 := rfl
  have hBridge22 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0) = N3.frac (-14456031305556114555455146863787270831502747177874726824873654285335536295408036254039396013145130115930509699101479726225162713796) (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14456031305556114555455146863787270831502747177874726824873654285335536295408036254039396013145130115930509699101479726225162713796 : Int) * (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 : Int) = (-28912062611112229110910293727574541663005494355749453649747308570671072590816072508078792026290260231861019398202959452450325427592 : Int) * 1 * 502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) = N3.frac (-28912062611112229110910293727574541663005494355749453649747308570671072590816072508078792026290260231861019398202959452450325427592) (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (289775044799040206524557038192654698505210129965977349554476089399121498826088849157883957129675410035099397055856823064650302887898943229772263249973507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15375015181 : Int) * (174496467339005570085404970017717359986809147467013101176751372800619288315919878840248572110399856411799366054977984560561 : Int) * (289775044799040206524557038192654698505210129965977349554476089399121498826088849157883957129675410035099397055856823064650302887898943229772263249973507 : Int) = (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541 : Int) * 534380798707 * 542263205377488358634235148243950278873488419773685499781899799949994348901441710269994895978258969137716482611134672280230566192193030356401 := rfl
  have hBridge32 : ((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) = N3.frac (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541) (289775044799040206524557038192654698505210129965977349554476089399121498826088849157883957129675410035099397055856823064650302887898943229772263249973507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (534380798707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15375015181 : Int) * (-15375015181 : Int) * (285562838026731252871849 : Int) = (236391091815980462761 : Int) * 534380798707 * 534380798707 := rfl
  have hBridge37 : (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) = N3.frac (236391091815980462761) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082F01LogY ^ 2) = (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogY) := pow_two q11EdgeS003G009082F01LogY
  have hBridge39 : (q11EdgeS003G009082F01LogY ^ 2) = N3.frac (236391091815980462761) (285562838026731252871849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 285562838026731252871849 - (236391091815980462761 : Int) * 1) * (285562838026731252871849 : Int) = (285326446934915272409088 : Int) * 1 * 285562838026731252871849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2)) = N3.frac (285326446934915272409088) (285562838026731252871849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (289775044799040206524557038192654698505210129965977349554476089399121498826088849157883957129675410035099397055856823064650302887898943229772263249973507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (285562838026731252871849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (289535166810383091672127494026012505757562004534994316943299394355031520733829700168753653534006567852393242788629634449204431852592760651257611271798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (285326446934915272409088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541 : Int) * 285562838026731252871849 * (289535166810383091672127494026012505757562004534994316943299394355031520733829700168753653534006567852393242788629634449204431852592760651257611271798784 : Int) = (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541 : Int) * 289775044799040206524557038192654698505210129965977349554476089399121498826088849157883957129675410035099397055856823064650302887898943229772263249973507 * (285326446934915272409088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))) = N3.frac (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541) (289535166810383091672127494026012505757562004534994316943299394355031520733829700168753653534006567852393242788629634449204431852592760651257611271798784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (289535166810383091672127494026012505757562004534994316943299394355031520733829700168753653534006567852393242788629634449204431852592760651257611271798784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541 : Int) * (144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392 : Int) = (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541 : Int) * 1 * 289535166810383091672127494026012505757562004534994316943299394355031520733829700168753653534006567852393242788629634449204431852592760651257611271798784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2)))) = N3.frac (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541) (144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G009082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G009082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G009082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1038011567053 : Int) * 274877906944 - (259502891763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G009082F01LogUp - q11EdgeS003G009082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1038011567052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (259502891763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1038011567052 : Int) = (1 : Int) * 1099511627776 * (259502891763 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082F01LogUp - q11EdgeS003G009082F01LogDown) / q11EdgeS003G009082F01LogDown) = N3.frac (1) (1038011567052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28912062611112229110910293727574541663005494355749453649747308570671072590816072508078792026290260231861019398202959452450325427592 : Int) * 144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392 - (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541 : Int) * 502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285) * (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) = (-1374896016398076888997738113556171947265866402386480195922745587729848563612587189767176635891101208630764124034888082026338880546353834241450768755755281 : Int) * 502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 * 144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) = N3.frac (-1374896016398076888997738113556171947265866402386480195922745587729848563612587189767176635891101208630764124034888082026338880546353834241450768755755281) (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1374896016398076888997738113556171947265866402386480195922745587729848563612587189767176635891101208630764124034888082026338880546353834241450768755755281 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680) * (2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 : Int) = (6184860599927919949823268849544235404974050423543661480178650693381001571327115045484060195295835391467543529800723946477754969082868637635782530811547544017946530123199 : Int) * 23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) + ((q11EdgeS003G009082F01LogK : Rat) * L2.lo)) = N3.frac (6184860599927919949823268849544235404974050423543661480178650693381001571327115045484060195295835391467543529800723946477754969082868637635782530811547544017946530123199) (2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28912062611112229110910293727574541663005494355749453649747308570671072590816072508078792026290260231861019398202959452450325427592 : Int) * 144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392 + (2682885834368081313506660880555254248764432602054994127318441321072112044058684061148502470010971000311635440621462593239408988876541 : Int) * 502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285) * (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) = (-1374896016398076888112385788214705113808668311803246293830482829051700501597501553813379661351735468451758308931267651923499185141271178472445802426496751 : Int) * 502301518526362850196963595408797091710539389457296656167895585695324747839496751268228149100898060915794226994371052033373767441285 * 144767583405191545836063747013006252878781002267497158471649697177515760366914850084376826767003283926196621394314817224602215926296380325628805635899392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) = N3.frac (-1374896016398076888112385788214705113808668311803246293830482829051700501597501553813379661351735468451758308931267651923499185141271178472445802426496751) (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1038011567052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1374896016398076888112385788214705113808668311803246293830482829051700501597501553813379661351735468451758308931267651923499185141271178472445802426496751 : Int) * 1038011567052 + (1 : Int) * 23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680) * (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) = (-1374896016375064956434499211623501851933645813034215047150601268232380307189990244884632085844585746593038639855394030432230661999164995734263096557532911 : Int) * 23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 * 1038011567052 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) + ((q11EdgeS003G009082F01LogUp - q11EdgeS003G009082F01LogDown) / q11EdgeS003G009082F01LogDown)) = N3.frac (-1374896016375064956434499211623501851933645813034215047150601268232380307189990244884632085844585746593038639855394030432230661999164995734263096557532911) (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1374896016375064956434499211623501851933645813034215047150601268232380307189990244884632085844585746593038639855394030432230661999164995734263096557532911 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680) * (2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 : Int) = (6184860599930114538738024242284494243206474459796717937285445029794768087155618248401131056338685815575420707024474654007337754562169767727967087268073154084829141561921 : Int) * 23886651261856605062950518257146031724998865374137031147822200034290100460540950263922176416555541847822442530061944842059365627838902753728752929923399680 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) + ((q11EdgeS003G009082F01LogUp - q11EdgeS003G009082F01LogDown) / q11EdgeS003G009082F01LogDown)) + ((q11EdgeS003G009082F01LogK : Rat) * L2.hi)) = N3.frac (6184860599930114538738024242284494243206474459796717937285445029794768087155618248401131056338685815575420707024474654007337754562169767727967087268073154084829141561921) (2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2985206553435 : Int) * 2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 ≤ (6184860599927919949823268849544235404974050423543661480178650693381001571327115045484060195295835391467543529800723946477754969082868637635782530811547544017946530123199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1362556718447603127495947729631868117443282484122411979042366413354051902133724203235487752668088691917888611004392313917433650317776598893308166707400692689550310375424 rfl
  have hInt115 : (6184860599927919949823268849544235404974050423543661480178650693381001571327115045484060195295835391467543529800723946477754969082868637635782530811547544017946530123199 : Int) * 1099511627776 < ((2985206553435 : Int)+1) * 2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915451862890955552366124095123422078498534358351288653798953627757903784487078701267588458932743469777824673494007882354402213543202743922925747660599307310449689624575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) + ((q11EdgeS003G009082F01LogK : Rat) * L2.lo))) = N3.frac (2985206553435) 1099511627776 := root129_rdn_cert (2985206553435 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2985206553437 : Int)-1) * 2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 < (6184860599930114538738024242284494243206474459796717937285445029794768087155618248401131056338685815575420707024474654007337754562169767727967087268073154084829141561921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1497524167070911624350044297379792644367606650367675645759218446043722112491135261894786238811244283388348330389260254140199688990975861400118354408953025588493807517695 rfl
  have hInt119 : (6184860599930114538738024242284494243206474459796717937285445029794768087155618248401131056338685815575420707024474654007337754562169767727967087268073154084829141561921 : Int) * 1099511627776 ≤ (2985206553437 : Int) * 2278008581338558679862071824755290195941816842473700632841320041111955686620802904503076211600832161695713284498400196271835863860979342816233914368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 780484414267647055512027527375497551574210192106024987082101595068233574129667642608289972789587878307364954109139942131636174870003481416115559959046974411506192482304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) + ((q11EdgeS003G009082F01LogUp - q11EdgeS003G009082F01LogDown) / q11EdgeS003G009082F01LogDown)) + ((q11EdgeS003G009082F01LogK : Rat) * L2.hi))) = N3.frac (2985206553437) 1099511627776 := root129_rup_cert (2985206553437 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082F01LogPositive.lo = N3.frac (2985206553435) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G009082F01LogPositive.hi = N3.frac (2985206553437) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2985206553435 : Int) * 1099511627776 = (2985206553435 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) + ((q11EdgeS003G009082F01LogK : Rat) * L2.lo))) = q11EdgeS003G009082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2985206553437 : Int) * 1099511627776 = (2985206553437 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082F01LogY * q11EdgeS003G009082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F01LogY) * q11EdgeS003G009082F01LogP6) / ((1 : Rat) - (q11EdgeS003G009082F01LogY ^ 2))))) + ((q11EdgeS003G009082F01LogUp - q11EdgeS003G009082F01LogDown) / q11EdgeS003G009082F01LogDown)) + ((q11EdgeS003G009082F01LogK : Rat) * L2.hi))) = q11EdgeS003G009082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082F01LogValue : QI := ⟨((2985206553435 : Rat) / 1099511627776), ((2985206553437 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082F01LogValue_exact : logI q11EdgeS003G009082F01LogArgument = q11EdgeS003G009082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082F01LogArgument q11EdgeS003G009082F01LogK q11EdgeS003G009082F01LogPositive q11EdgeS003G009082F01LogValue q11EdgeS003G009082F01LogK_exact q11EdgeS003G009082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F01LogArgument = N3.frac (385703435402409682642960414318341413323533641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (385703435402409682642960414318341413323533641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385703435402409682642960414318341413323533640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F01LogPositive.lo = N3.frac (2985206553435) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G009082F01LogPositive.hi = N3.frac (2985206553437) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G009082F01LogValue.lo = N3.frac (2985206553435) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G009082F01LogValue.hi = N3.frac (2985206553437) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2985206553435 : Int) * 1099511627776 = (2985206553435 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G009082F01LogPositive.lo = q11EdgeS003G009082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2985206553437 : Int) * 1099511627776 = (2985206553437 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G009082F01LogPositive.hi = q11EdgeS003G009082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082F01AtanMagnitude : Rat := ((19603795091247841294621 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082F01AtanReduced : Rat := ((1180954454150000000000 : Rat) / 19603795091247841294621)
def q11EdgeS003G009082F01AtanRatio : Rat := ((1180954454150000000000 : Rat) / 19603795091247841294621)
def q11EdgeS003G009082F01AtanDown : Rat := ((66235805269 : Rat) / 1099511627776)
def q11EdgeS003G009082F01AtanUp : Rat := ((33117902635 : Rat) / 549755813888)
def q11EdgeS003G009082F01AtanIndex : Nat := 0
theorem q11EdgeS003G009082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082F01AtanArgument = q11EdgeS003G009082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082F01AtanArgument = N3.frac (19603795091247841294621) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (19603795091247841294621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19603795091247841294621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082F01AtanMagnitude = N3.frac (19603795091247841294621) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19603795091247841294621 : Int) * 1180954454150000000000 = (19603795091247841294621 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082F01AtanArgument = q11EdgeS003G009082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082F01AtanMagnitude = q11EdgeS003G009082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G009082F01AtanMagnitude = N3.frac (19603795091247841294621) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (19603795091247841294621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18422840637097841294620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (19603795091247841294621 : Int) = (1180954454150000000000 : Int) * 1 * (19603795091247841294621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082F01AtanMagnitude) = N3.frac (1180954454150000000000) (19603795091247841294621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082F01AtanReduced = N3.frac (1180954454150000000000) (19603795091247841294621) := rfl
  have hInt14 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 19603795091247841294621 = (1180954454150000000000 : Int) * 19603795091247841294621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082F01AtanMagnitude) = q11EdgeS003G009082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082F01AtanIndex_exact : atIdx q11EdgeS003G009082F01AtanReduced = q11EdgeS003G009082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G009082F01AtanReduced = N3.frac (1180954454150000000000) (19603795091247841294621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19603795091247841294621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19603795091247841294620 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1180954454150000000000 : Int) * 8 < (1 : Int) * 19603795091247841294621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10156159458047841294620 rfl
  have hBridge13 : q11EdgeS003G009082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082F01AtanIndex]
theorem q11EdgeS003G009082F01AtanRatio_exact : (q11EdgeS003G009082F01AtanReduced - (q11EdgeS003G009082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082F01AtanReduced * ((q11EdgeS003G009082F01AtanIndex : Rat) / 4)) = q11EdgeS003G009082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G009082F01AtanReduced = N3.frac (1180954454150000000000) (19603795091247841294621) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 1 - (0 : Int) * 19603795091247841294621) * (19603795091247841294621 : Int) = (1180954454150000000000 : Int) * 19603795091247841294621 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082F01AtanReduced - ((q11EdgeS003G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1180954454150000000000) (19603795091247841294621) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19603795091247841294621 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082F01AtanReduced * ((q11EdgeS003G009082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082F01AtanReduced * ((q11EdgeS003G009082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1180954454150000000000 : Int) * 1 * (19603795091247841294621 : Int) = (1180954454150000000000 : Int) * 19603795091247841294621 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F01AtanReduced - ((q11EdgeS003G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F01AtanReduced * ((q11EdgeS003G009082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1180954454150000000000) (19603795091247841294621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082F01AtanRatio = N3.frac (1180954454150000000000) (19603795091247841294621) := rfl
  have hInt35 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19603795091247841294621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1180954454150000000000 : Int) * 19603795091247841294621 = (1180954454150000000000 : Int) * 19603795091247841294621 := rfl
  have hBridge38 : ((q11EdgeS003G009082F01AtanReduced - ((q11EdgeS003G009082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F01AtanReduced * ((q11EdgeS003G009082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082F01AtanDown_exact : rdn q11EdgeS003G009082F01AtanRatio = q11EdgeS003G009082F01AtanDown := by
  have hBridge1 : q11EdgeS003G009082F01AtanRatio = N3.frac (1180954454150000000000) (19603795091247841294621) := rfl
  have hInt2 : 0 < (19603795091247841294621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66235805269 : Int) * 19603795091247841294621 ≤ (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14513956263266586841951 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 < ((66235805269 : Int)+1) * 19603795091247841294621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5089838827981254452669 rfl
  have hBridge5 : (rdn q11EdgeS003G009082F01AtanRatio) = N3.frac (66235805269) 1099511627776 := root129_rdn_cert (66235805269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66235805269 : Int) * 1099511627776 = (66235805269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082F01AtanRatio) = q11EdgeS003G009082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082F01AtanUp_exact : rup q11EdgeS003G009082F01AtanRatio = q11EdgeS003G009082F01AtanUp := by
  have hBridge1 : q11EdgeS003G009082F01AtanRatio = N3.frac (1180954454150000000000) (19603795091247841294621) := rfl
  have hInt2 : 0 < (19603795091247841294621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66235805270 : Int)-1) * 19603795091247841294621 < (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14513956263266586841950 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 ≤ (66235805270 : Int) * 19603795091247841294621 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5089838827981254452670 rfl
  have hBridge5 : (rup q11EdgeS003G009082F01AtanRatio) = N3.frac (66235805270) 1099511627776 := root129_rup_cert (66235805270 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F01AtanUp = N3.frac (33117902635) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66235805270 : Int) * 549755813888 = (33117902635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082F01AtanRatio) = q11EdgeS003G009082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082F01AtanH0 : Rat := ((8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G009082F01AtanH1 : Rat := ((2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G009082F01AtanH2 : Rat := ((1221260070320209589081694711175453350161695736965591002627897226392103826893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G009082F01AtanH3 : Rat := ((144281483814272142344139058612782509952189315698575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G009082F01AtanH4 : Rat := ((13258699378664224928306687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G009082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F01AtanP1 : Rat := ((4387181899632888162361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G009082F01AtanP2 : Rat := ((19247365020466437181403652033134683497094321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G009082F01AtanP3 : Rat := ((84441691433417547217369076195078433405371115507784956900779051881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G009082F01AtanP4 : Rat := ((370461060231074973778969656929812559575532467003380397180543686173198741973249970451041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G009082F01AtanP5 : Rat := ((1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G009082F01AtanP6 : Rat := ((7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G009082F01AtanH6_exact : hsum (-q11EdgeS003G009082F01AtanDown ^ 2) 6 0 = q11EdgeS003G009082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge8 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (-4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082F01AtanH5_exact : hsum (-q11EdgeS003G009082F01AtanDown ^ 2) 5 1 = q11EdgeS003G009082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge8 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (-4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4387181899632888162361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH6)) = q11EdgeS003G009082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F01AtanDown ^ 2) 5 0 q11EdgeS003G009082F01AtanH6 q11EdgeS003G009082F01AtanH5 q11EdgeS003G009082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d25541bd6448be5 : q11EdgeS003G009082F01AtanH4 = N3.frac (13258699378664224928306687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanH4_exact : hsum (-q11EdgeS003G009082F01AtanDown ^ 2) 4 2 = q11EdgeS003G009082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge8 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (-4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F01AtanH4 = N3.frac (13258699378664224928306687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d25541bd6448be5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4387181899632888162361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4387181899632888162361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH5) = N3.frac (-4387181899632888162361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4387181899632888162361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258699378664224928306687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH5)) = N3.frac (13258699378664224928306687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258699378664224928306687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258699378664224928306687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH5)) = q11EdgeS003G009082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F01AtanDown ^ 2) 4 1 q11EdgeS003G009082F01AtanH5 q11EdgeS003G009082F01AtanH4 q11EdgeS003G009082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fe47d688276012fb : q11EdgeS003G009082F01AtanH3 = N3.frac (144281483814272142344139058612782509952189315698575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanH3_exact : hsum (-q11EdgeS003G009082F01AtanDown ^ 2) 3 3 = q11EdgeS003G009082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge8 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (-4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F01AtanH3 = N3.frac (144281483814272142344139058612782509952189315698575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe47d688276012fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F01AtanH4 = N3.frac (13258699378664224928306687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d25541bd6448be5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4387181899632888162361 : Int) * (13258699378664224928306687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-58168325926749508289391403732786999106858008007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH4) = N3.frac (-58168325926749508289391403732786999106858008007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-58168325926749508289391403732786999106858008007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144281483814272142344139058612782509952189315698575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH4)) = N3.frac (144281483814272142344139058612782509952189315698575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144281483814272142344139058612782509952189315698575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144281483814272142344139058612782509952189315698575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH4)) = q11EdgeS003G009082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F01AtanDown ^ 2) 3 2 q11EdgeS003G009082F01AtanH4 q11EdgeS003G009082F01AtanH3 q11EdgeS003G009082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4902f1f4f204355e : q11EdgeS003G009082F01AtanH2 = N3.frac (1221260070320209589081694711175453350161695736965591002627897226392103826893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanH2_exact : hsum (-q11EdgeS003G009082F01AtanDown ^ 2) 2 4 = q11EdgeS003G009082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge8 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (-4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F01AtanH2 = N3.frac (1221260070320209589081694711175453350161695736965591002627897226392103826893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4902f1f4f204355e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F01AtanH3 = N3.frac (144281483814272142344139058612782509952189315698575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe47d688276012fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4387181899632888162361 : Int) * (144281483814272142344139058612782509952189315698575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-632989114242150263906091367877836261350120713842587070075174220736335575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH3) = N3.frac (-632989114242150263906091367877836261350120713842587070075174220736335575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-632989114242150263906091367877836261350120713842587070075174220736335575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221260070320209589081694711175453350161695736965591002627897226392103826893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH3)) = N3.frac (1221260070320209589081694711175453350161695736965591002627897226392103826893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221260070320209589081694711175453350161695736965591002627897226392103826893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221260070320209589081694711175453350161695736965591002627897226392103826893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH3)) = q11EdgeS003G009082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F01AtanDown ^ 2) 2 3 q11EdgeS003G009082F01AtanH3 q11EdgeS003G009082F01AtanH2 q11EdgeS003G009082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2779fb86bc51cbde : q11EdgeS003G009082F01AtanH1 = N3.frac (2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanH1_exact : hsum (-q11EdgeS003G009082F01AtanDown ^ 2) 1 5 = q11EdgeS003G009082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge8 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (-4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F01AtanH1 = N3.frac (2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2779fb86bc51cbde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F01AtanH2 = N3.frac (1221260070320209589081694711175453350161695736965591002627897226392103826893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4902f1f4f204355e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4387181899632888162361 : Int) * (1221260070320209589081694711175453350161695736965591002627897226392103826893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5357890075253211684775262152787266646207745581395822709746132652001228383358466390850026422174373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH2) = N3.frac (-5357890075253211684775262152787266646207745581395822709746132652001228383358466390850026422174373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5357890075253211684775262152787266646207745581395822709746132652001228383358466390850026422174373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH2)) = N3.frac (2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH2)) = q11EdgeS003G009082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F01AtanDown ^ 2) 1 4 q11EdgeS003G009082F01AtanH2 q11EdgeS003G009082F01AtanH1 q11EdgeS003G009082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f636019f75aa0c47 : q11EdgeS003G009082F01AtanH0 = N3.frac (8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanH0_exact : hsum (-q11EdgeS003G009082F01AtanDown ^ 2) 0 6 = q11EdgeS003G009082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge8 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (-4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F01AtanH0 = N3.frac (8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f636019f75aa0c47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F01AtanH1 = N3.frac (2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2779fb86bc51cbde
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4387181899632888162361 : Int) * (2461707136413397933481474808473045425719915977740538126579086924382662554893281368885671183989570907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10799956991069968500689567298098362227693784573229330336078672702385094845158724567023932552884315085906663048920138031427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH1) = N3.frac (-10799956991069968500689567298098362227693784573229330336078672702385094845158724567023932552884315085906663048920138031427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10799956991069968500689567298098362227693784573229330336078672702385094845158724567023932552884315085906663048920138031427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH1)) = N3.frac (8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F01AtanDown ^ 2)) * q11EdgeS003G009082F01AtanH1)) = q11EdgeS003G009082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F01AtanDown ^ 2) 0 5 q11EdgeS003G009082F01AtanH1 q11EdgeS003G009082F01AtanH0 q11EdgeS003G009082F01AtanH1_exact hBridge33
theorem q11EdgeS003G009082F01AtanP0_exact : (q11EdgeS003G009082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82702655b6dd01aa : q11EdgeS003G009082F01AtanP1 = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanP1_exact : (q11EdgeS003G009082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G009082F01AtanP1 = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82702655b6dd01aa
  have hBridge2 : q11EdgeS003G009082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge10 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4387181899632888162361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F01AtanP0 * (q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4387181899632888162361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4387181899632888162361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F01AtanP0 * (q11EdgeS003G009082F01AtanDown ^ 2)) = q11EdgeS003G009082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01AtanDown ^ 2) 0 q11EdgeS003G009082F01AtanP0 q11EdgeS003G009082F01AtanP1 q11EdgeS003G009082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f73b293c3e39ccc9 : q11EdgeS003G009082F01AtanP2 = N3.frac (19247365020466437181403652033134683497094321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanP2_exact : (q11EdgeS003G009082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G009082F01AtanP2 = N3.frac (19247365020466437181403652033134683497094321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f73b293c3e39ccc9
  have hBridge2 : q11EdgeS003G009082F01AtanP1 = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82702655b6dd01aa
  have hBridge3 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge10 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4387181899632888162361 : Int) * (4387181899632888162361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19247365020466437181403652033134683497094321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F01AtanP1 * (q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (19247365020466437181403652033134683497094321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19247365020466437181403652033134683497094321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19247365020466437181403652033134683497094321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F01AtanP1 * (q11EdgeS003G009082F01AtanDown ^ 2)) = q11EdgeS003G009082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01AtanDown ^ 2) 1 q11EdgeS003G009082F01AtanP1 q11EdgeS003G009082F01AtanP2 q11EdgeS003G009082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4787ff33c87e4b9b : q11EdgeS003G009082F01AtanP3 = N3.frac (84441691433417547217369076195078433405371115507784956900779051881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanP3_exact : (q11EdgeS003G009082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G009082F01AtanP3 = N3.frac (84441691433417547217369076195078433405371115507784956900779051881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4787ff33c87e4b9b
  have hBridge2 : q11EdgeS003G009082F01AtanP2 = N3.frac (19247365020466437181403652033134683497094321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f73b293c3e39ccc9
  have hBridge3 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge10 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19247365020466437181403652033134683497094321 : Int) * (4387181899632888162361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (84441691433417547217369076195078433405371115507784956900779051881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F01AtanP2 * (q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (84441691433417547217369076195078433405371115507784956900779051881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84441691433417547217369076195078433405371115507784956900779051881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (84441691433417547217369076195078433405371115507784956900779051881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F01AtanP2 * (q11EdgeS003G009082F01AtanDown ^ 2)) = q11EdgeS003G009082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01AtanDown ^ 2) 2 q11EdgeS003G009082F01AtanP2 q11EdgeS003G009082F01AtanP3 q11EdgeS003G009082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_79f59c410bfb5c74 : q11EdgeS003G009082F01AtanP4 = N3.frac (370461060231074973778969656929812559575532467003380397180543686173198741973249970451041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanP4_exact : (q11EdgeS003G009082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G009082F01AtanP4 = N3.frac (370461060231074973778969656929812559575532467003380397180543686173198741973249970451041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79f59c410bfb5c74
  have hBridge2 : q11EdgeS003G009082F01AtanP3 = N3.frac (84441691433417547217369076195078433405371115507784956900779051881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4787ff33c87e4b9b
  have hBridge3 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge10 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84441691433417547217369076195078433405371115507784956900779051881 : Int) * (4387181899632888162361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (370461060231074973778969656929812559575532467003380397180543686173198741973249970451041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F01AtanP3 * (q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (370461060231074973778969656929812559575532467003380397180543686173198741973249970451041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (370461060231074973778969656929812559575532467003380397180543686173198741973249970451041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (370461060231074973778969656929812559575532467003380397180543686173198741973249970451041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F01AtanP3 * (q11EdgeS003G009082F01AtanDown ^ 2)) = q11EdgeS003G009082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01AtanDown ^ 2) 3 q11EdgeS003G009082F01AtanP3 q11EdgeS003G009082F01AtanP4 q11EdgeS003G009082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_33682204652808bb : q11EdgeS003G009082F01AtanP5 = N3.frac (1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanP5_exact : (q11EdgeS003G009082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G009082F01AtanP5 = N3.frac (1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33682204652808bb
  have hBridge2 : q11EdgeS003G009082F01AtanP4 = N3.frac (370461060231074973778969656929812559575532467003380397180543686173198741973249970451041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_79f59c410bfb5c74
  have hBridge3 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge10 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (370461060231074973778969656929812559575532467003380397180543686173198741973249970451041 : Int) * (4387181899632888162361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F01AtanP4 * (q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F01AtanP4 * (q11EdgeS003G009082F01AtanDown ^ 2)) = q11EdgeS003G009082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01AtanDown ^ 2) 4 q11EdgeS003G009082F01AtanP4 q11EdgeS003G009082F01AtanP5 q11EdgeS003G009082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb872c1a178d94b2 : q11EdgeS003G009082F01AtanP6 = N3.frac (7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanP6_exact : (q11EdgeS003G009082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G009082F01AtanP6 = N3.frac (7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb872c1a178d94b2
  have hBridge2 : q11EdgeS003G009082F01AtanP5 = N3.frac (1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33682204652808bb
  have hBridge3 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66235805269 : Int) * (66235805269 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4387181899632888162361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F01AtanDown ^ 2) = (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanDown) := pow_two q11EdgeS003G009082F01AtanDown
  have hBridge10 : (q11EdgeS003G009082F01AtanDown ^ 2) = N3.frac (4387181899632888162361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1625280057964581301910948083935301940794922842509981827541774182904438698799650648741779113724515888809467801 : Int) * (4387181899632888162361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F01AtanP5 * (q11EdgeS003G009082F01AtanDown ^ 2)) = N3.frac (7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F01AtanP5 * (q11EdgeS003G009082F01AtanDown ^ 2)) = q11EdgeS003G009082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F01AtanDown ^ 2) 5 q11EdgeS003G009082F01AtanP5 q11EdgeS003G009082F01AtanP6 q11EdgeS003G009082F01AtanP5_exact hBridge19
def q11EdgeS003G009082F01AtanSeries : QI := ⟨((9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Rat) / (45045 * 2 ^ 520)), ((9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G009082F01AtanShifted : QI := ⟨((9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Rat) / (45045 * 2 ^ 520)), ((9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G009082F01AtanPositive : QI := ⟨((4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G009082F01AtanValue : QI := ⟨((1660952969965 : Rat) / 1099511627776), ((1660952969967 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_55c404bc51639587 : q11EdgeS003G009082F01AtanSeries.lo = N3.frac (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e190a12dff8e862 : q11EdgeS003G009082F01AtanSeries.hi = N3.frac (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanSeries_exact : atser q11EdgeS003G009082F01AtanRatio = q11EdgeS003G009082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082F01AtanRatio q11EdgeS003G009082F01AtanDown q11EdgeS003G009082F01AtanUp q11EdgeS003G009082F01AtanH0 q11EdgeS003G009082F01AtanP6 q11EdgeS003G009082F01AtanSeries
    q11EdgeS003G009082F01AtanDown_exact q11EdgeS003G009082F01AtanUp_exact q11EdgeS003G009082F01AtanH0_exact q11EdgeS003G009082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F01AtanDown = N3.frac (66235805269) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082F01AtanUp = N3.frac (33117902635) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082F01AtanH0 = N3.frac (8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f636019f75aa0c47
  have hBridge7 : q11EdgeS003G009082F01AtanP6 = N3.frac (7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb872c1a178d94b2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (66235805269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66235805269 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (66235805269 : Int) * (8936695870580068294657070363692337782324736787580030141622155997710958915443196014824697216562793270839497827836649926516413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (591929247432017829637626625743556693177432575983831494213635616440323484470554968068925482008139496598028554278336832074064291000380097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanH0) = N3.frac (591929247432017829637626625743556693177432575983831494213635616440323484470554968068925482008139496598028554278336832074064291000380097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66235805269 : Int) * (7130399252136502380064748965960890232264142396286795537965136373216286586708962863437025328379424660013673891633504779633289638161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (472287736354736603852723740120754634894131916731739217928676869327382865576551547799567449695160351126922234763506230899771329703107467270309 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanP6) = N3.frac (472287736354736603852723740120754634894131916731739217928676869327382865576551547799567449695160351126922234763506230899771329703107467270309) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (472287736354736603852723740120754634894131916731739217928676869327382865576551547799567449695160351126922234763506230899771329703107467270309 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (472287736354736603852723740120754634894131916731739217928676869327382865576551547799567449695160351126922234763506230899771329703107467270309 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanP6) / (13 : Rat)) = N3.frac (472287736354736603852723740120754634894131916731739217928676869327382865576551547799567449695160351126922234763506230899771329703107467270309) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((591929247432017829637626625743556693177432575983831494213635616440323484470554968068925482008139496598028554278336832074064291000380097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (472287736354736603852723740120754634894131916731739217928676869327382865576551547799567449695160351126922234763506230899771329703107467270309 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanH0) - ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanP6) / (13 : Rat))) = N3.frac (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((591929247432017829637626625743556693177432575983831494213635616440323484470554968068925482008139496598028554278336832074064291000380097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (472287736354736603852723740120754634894131916731739217928676869327382865576551547799567449695160351126922234763506230899771329703107467270309 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9302781157873097859038176196058394557353281659257425009595578857403054013473412471593720607076313297852795278987058894958121489068574188162492987333619905548621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanH0) + ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanP6) / (13 : Rat))) = N3.frac (9302781157873097859038176196058394557353281659257425009595578857403054013473412471593720607076313297852795278987058894958121489068574188162492987333619905548621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33117902635 : Int) * 1099511627776 - (66235805269 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G009082F01AtanUp - q11EdgeS003G009082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9302781157873097859038176196058394557353281659257425009595578857403054013473412471593720607076313297852795278987058894958121489068574188162492987333619905548621 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanH0) + ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F01AtanUp - q11EdgeS003G009082F01AtanDown)) = N3.frac (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082F01AtanSeries.lo = N3.frac (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55c404bc51639587
  have hBridge52 : q11EdgeS003G009082F01AtanSeries.hi = N3.frac (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e190a12dff8e862
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanH0) - ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanP6) / (13 : Rat))) = q11EdgeS003G009082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanH0) + ((q11EdgeS003G009082F01AtanDown * q11EdgeS003G009082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F01AtanUp - q11EdgeS003G009082F01AtanDown)) = q11EdgeS003G009082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2da403ce01946dc0 : q11EdgeS003G009082F01AtanShifted.lo = N3.frac (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c7cca6164a89b8a : q11EdgeS003G009082F01AtanShifted.hi = N3.frac (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanShifted_exact : atanS q11EdgeS003G009082F01AtanReduced = q11EdgeS003G009082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082F01AtanReduced q11EdgeS003G009082F01AtanRatio q11EdgeS003G009082F01AtanIndex q11EdgeS003G009082F01AtanSeries q11EdgeS003G009082F01AtanShifted
    q11EdgeS003G009082F01AtanIndex_exact q11EdgeS003G009082F01AtanRatio_exact q11EdgeS003G009082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F01AtanSeries.lo = N3.frac (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55c404bc51639587
  have hBridge5 : q11EdgeS003G009082F01AtanSeries.hi = N3.frac (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e190a12dff8e862
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082F01AtanSeries.lo) = N3.frac (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082F01AtanSeries.hi) = N3.frac (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082F01AtanShifted.lo = N3.frac (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da403ce01946dc0
  have hBridge17 : q11EdgeS003G009082F01AtanShifted.hi = N3.frac (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7cca6164a89b8a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082F01AtanSeries.lo) = q11EdgeS003G009082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082F01AtanSeries.hi) = q11EdgeS003G009082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_44621fe2634268a4 : q11EdgeS003G009082F01AtanPositive.lo = N3.frac (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01ebd26a43d4b070 : q11EdgeS003G009082F01AtanPositive.hi = N3.frac (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F01AtanPositive_exact : atanP q11EdgeS003G009082F01AtanMagnitude = q11EdgeS003G009082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082F01AtanMagnitude q11EdgeS003G009082F01AtanReduced q11EdgeS003G009082F01AtanShifted q11EdgeS003G009082F01AtanPositive
    q11EdgeS003G009082F01AtanReduced_exact q11EdgeS003G009082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F01AtanMagnitude = N3.frac (19603795091247841294621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (19603795091247841294621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18422840637097841294620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082F01AtanShifted.lo = N3.frac (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2da403ce01946dc0
  have hBridge24 : q11EdgeS003G009082F01AtanShifted.hi = N3.frac (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7cca6164a89b8a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9302781158013717022487160066120978604569314835499870612931922482893504738719737341568856949434632486265290274827953299070485250396899642226966528145241746526541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F01AtanShifted.hi) = N3.frac (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9302781157873094586084163257733729857977762622427805193261395906450273767742708032830462161574087046850368891525825585387034577970394052747178144798871722307251 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F01AtanShifted.lo) = N3.frac (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082F01AtanPositive.lo = N3.frac (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44621fe2634268a4
  have hBridge46 : q11EdgeS003G009082F01AtanPositive.hi = N3.frac (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01ebd26a43d4b070
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F01AtanShifted.hi) = q11EdgeS003G009082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F01AtanShifted.lo) = q11EdgeS003G009082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082F01AtanValue_exact : atanI q11EdgeS003G009082F01AtanArgument = q11EdgeS003G009082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082F01AtanArgument q11EdgeS003G009082F01AtanMagnitude q11EdgeS003G009082F01AtanPositive q11EdgeS003G009082F01AtanValue
    q11EdgeS003G009082F01AtanMagnitude_exact q11EdgeS003G009082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F01AtanArgument = N3.frac (19603795091247841294621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (19603795091247841294621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19603795091247841294621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F01AtanPositive.lo = N3.frac (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44621fe2634268a4
  have hBridge10 : q11EdgeS003G009082F01AtanPositive.hi = N3.frac (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01ebd26a43d4b070
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660952969965 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 517818791862139508328924411084162068564358537845839389590202886366194584645968509785057805221505432662485173837620878405954579434675826696141186062560671680112748749737951232 rfl
  have hInt13 : (4454838126461185899084972294868562734969388095617579796041592978035681864012604520021216563276652113122170374300905127795648953397791686525517004392952722362050007475481936807 : Int) * 1099511627776 < ((1660952969965 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2431178806791494702365958186787822007667614281434357679255294307151612352535002796709280220954901622514748639892897989566249246987512323905602484442708166719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G009082F01AtanPositive.lo) = N3.frac (1660952969965) 1099511627776 := root129_rdn_cert (1660952969965 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660952969967 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 517887446894966674679259132427903626114671335117324364668239644354460117722436170511679362125605482277469842999316449798617150565652660768042664231927539385878453218101428223 rfl
  have hInt17 : (4454838126463868059217877469789383105321560022436591843110194221229892277971963943182454790541073842812427887935322008684699083351044073145189661085838848208352678769902812249 : Int) * 1099511627776 ≤ (1660952969967 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2431110151758667536015623465444080450117301484162872704177257549163346819458535135982658664050801572899763970731202418173586675856535489833701006273341299014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G009082F01AtanPositive.hi) = N3.frac (1660952969967) 1099511627776 := root129_rup_cert (1660952969967 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082F01AtanValue.lo = N3.frac (1660952969965) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G009082F01AtanValue.hi = N3.frac (1660952969967) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660952969965 : Int) * 1099511627776 = (1660952969965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082F01AtanPositive.lo) = q11EdgeS003G009082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660952969967 : Int) * 1099511627776 = (1660952969967 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082F01AtanPositive.hi) = q11EdgeS003G009082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082F01 : EV := ⟨⟨((1913167531477 : Rat) / 1099511627776), ((956583765741 : Rat) / 549755813888)⟩, ⟨((2985206553435 : Rat) / 2199023255552), ((2985206553437 : Rat) / 2199023255552)⟩, ⟨((1660952969965 : Rat) / 1099511627776), ((1660952969967 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G009082F01AtU_exact : edge q11EdgeS003G009082F01U q11EdgeS003G009082Y = q11EdgeS003G009082F01 := by
  refine q11Edge082_exact q11EdgeS003G009082F01U q11EdgeS003G009082Y q11EdgeS003G009082F01LogArgument q11EdgeS003G009082F01AtanArgument q11EdgeS003G009082F01LogValue q11EdgeS003G009082F01AtanValue q11EdgeS003G009082F01
    q11EdgeS003G009082F01LogArgument_exact q11EdgeS003G009082F01AtanArgument_exact q11EdgeS003G009082F01LogValue_exact q11EdgeS003G009082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F01U = N3.frac (19603795091247841294621) (5053189428987880645000) := rfl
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
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (19603795091247841294621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19603795091247841294621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082F01LogValue.lo = N3.frac (2985206553435) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G009082F01LogValue.hi = N3.frac (2985206553437) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2985206553435 : Int) * (2199023255552 : Int) = (2985206553435 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.lo) = N3.frac (2985206553435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2985206553437 : Int) * (2199023255552 : Int) = (2985206553437 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.hi) = N3.frac (2985206553437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082F01AtanValue.lo = N3.frac (1660952969965) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G009082F01AtanValue.hi = N3.frac (1660952969967) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2985206553435 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (786183297883 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.lo) - (1 : Rat)) = N3.frac (786183297883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19603795091247841294621 : Int) * (786183297883 : Int) * (11112081069053881216320709591040000 : Int) = (15412176275859794778709730008587343 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.lo) - (1 : Rat))) = N3.frac (15412176275859794778709730008587343) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (1660952969965 : Int) * (8681313335198344700250554368 : Int) = (3064859075021621749382421875 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082F01AtanValue.lo) = N3.frac (3064859075021621749382421875) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15412176275859794778709730008587343 : Int) * 8681313335198344700250554368 + (3064859075021621749382421875 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (19335195891887470617919230008587343 : Int) * 11112081069053881216320709591040000 * 8681313335198344700250554368 := rfl
  have hBridge57 : ((q11EdgeS003G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F01AtanValue.lo)) = N3.frac (19335195891887470617919230008587343) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2985206553437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (786183297885 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.hi) - (1 : Rat)) = N3.frac (786183297885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2222416213810776243264141918208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19603795091247841294621 : Int) * (786183297885 : Int) * (2222416213810776243264141918208000 : Int) = (3082435255179800473778445138235317 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.hi) - (1 : Rat))) = N3.frac (3082435255179800473778445138235317) (2222416213810776243264141918208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (1660952969967 : Int) * (8681313335198344700250554368 : Int) = (3064859075025312232051640625 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082F01AtanValue.hi) = N3.frac (3064859075025312232051640625) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2222416213810776243264141918208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2222416213810776243264141918208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3082435255179800473778445138235317 : Int) * 8681313335198344700250554368 + (3064859075025312232051640625 : Int) * 2222416213810776243264141918208000) * (2222416213810776243264141918208000 : Int) = (3867039178386280405183665138235317 : Int) * 2222416213810776243264141918208000 * 8681313335198344700250554368 := rfl
  have hBridge77 : ((q11EdgeS003G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F01AtanValue.hi)) = N3.frac (3867039178386280405183665138235317) (2222416213810776243264141918208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1913167531477 : Int) * 11112081069053881216320709591040000 ≤ (19335195891887470617919230008587343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2903829593474928191420963034759168 rfl
  have hInt80 : (19335195891887470617919230008587343 : Int) * 1099511627776 < ((1913167531477 : Int)+1) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8208251475578953024899746556280831 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F01AtanValue.lo))) = N3.frac (1913167531477) 1099511627776 := root129_rdn_cert (1913167531477 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2222416213810776243264141918208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1913167531482 : Int)-1) * 2222416213810776243264141918208000 < (3867039178386280405183665138235317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1351719847367336885161883695316991 rfl
  have hInt84 : (3867039178386280405183665138235317 : Int) * 1099511627776 ≤ (1913167531482 : Int) * 2222416213810776243264141918208000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870696366443439358102258222891008 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F01AtanValue.hi))) = N3.frac (1913167531482) 1099511627776 := root129_rup_cert (1913167531482 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082F01.g.lo = N3.frac (1913167531477) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1913167531477 : Int) * 1099511627776 = (1913167531477 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F01AtanValue.lo))) = q11EdgeS003G009082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082F01.g.hi = N3.frac (956583765741) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1913167531482 : Int) * 549755813888 = (956583765741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F01AtanValue.hi))) = q11EdgeS003G009082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082F01.l.lo = N3.frac (2985206553435) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2985206553435 : Int) * 2199023255552 = (2985206553435 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.lo) = q11EdgeS003G009082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082F01.l.hi = N3.frac (2985206553437) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2985206553437 : Int) * 2199023255552 = (2985206553437 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F01LogValue.hi) = q11EdgeS003G009082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082F01.a.lo = N3.frac (1660952969965) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1660952969965 : Int) * 1099511627776 = (1660952969965 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G009082F01AtanValue.lo = q11EdgeS003G009082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082F01.a.hi = N3.frac (1660952969967) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1660952969967 : Int) * 1099511627776 = (1660952969967 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G009082F01AtanValue.hi = q11EdgeS003G009082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082F01_exact : edge (q11EdgeS003G009082X + frequencyEdge 1) q11EdgeS003G009082Y = q11EdgeS003G009082F01 := by
  rw [q11EdgeS003G009082F01U_exact]
  exact q11EdgeS003G009082F01AtU_exact

end Li2Lean.P0.Q11Data
end
