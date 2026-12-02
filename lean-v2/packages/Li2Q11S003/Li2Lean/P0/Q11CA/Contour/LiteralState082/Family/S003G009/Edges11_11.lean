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
def q11EdgeS003G009082F02U : Rat := ((24656984520235721939621 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082F02LogArgument : Rat := ((609361539053920739284796808166658686369623641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082F02AtanArgument : Rat := ((24656984520235721939621 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082F02U_exact : q11EdgeS003G009082X + frequencyEdge 2 = q11EdgeS003G009082F02U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 2 + (5 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (24656984520235721939621 : Int) * 5053189428987880645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G009082X + frequencyEdge 2) = N3.frac (24656984520235721939621) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082F02U = N3.frac (24656984520235721939621) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24656984520235721939621 : Int) * 5053189428987880645000 = (24656984520235721939621 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X + frequencyEdge 2) = q11EdgeS003G009082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082F02LogArgument_exact : q11EdgeS003G009082F02U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082F02LogArgument := by
  have hBridge1 : q11EdgeS003G009082F02U = N3.frac (24656984520235721939621) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24656984520235721939621 : Int) * (24656984520235721939621 : Int) * (25534723405234863247855550288765616025000000 : Int) = (607966885631144014832574308166658686369623641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082F02U * q11EdgeS003G009082F02U) = N3.frac (607966885631144014832574308166658686369623641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02U ^ 2) = (q11EdgeS003G009082F02U * q11EdgeS003G009082F02U) := pow_two q11EdgeS003G009082F02U
  have hBridge8 : (q11EdgeS003G009082F02U ^ 2) = N3.frac (607966885631144014832574308166658686369623641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((607966885631144014832574308166658686369623641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (609361539053920739284796808166658686369623641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082F02U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (609361539053920739284796808166658686369623641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082F02LogArgument = N3.frac (609361539053920739284796808166658686369623641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (609361539053920739284796808166658686369623641 : Int) * 25534723405234863247855550288765616025000000 = (609361539053920739284796808166658686369623641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082F02U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082F02AtanArgument_exact : q11EdgeS003G009082F02U / q11EdgeS003G009082Y = q11EdgeS003G009082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G009082F02U = N3.frac (24656984520235721939621) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24656984520235721939621 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (24656984520235721939621 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082F02U / q11EdgeS003G009082Y) = N3.frac (24656984520235721939621) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082F02AtanArgument = N3.frac (24656984520235721939621) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24656984520235721939621 : Int) * 1180954454150000000000 = (24656984520235721939621 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082F02U / q11EdgeS003G009082Y) = q11EdgeS003G009082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082F02LogK : Int := 5
def q11EdgeS003G009082F02LogDown : Rat := ((819962007073 : Rat) / 1099511627776)
def q11EdgeS003G009082F02LogUp : Rat := ((409981003537 : Rat) / 549755813888)
def q11EdgeS003G009082F02LogY : Rat := ((-279549620703 : Rat) / 1919473634849)
theorem q11EdgeS003G009082F02LogK_exact : logRed q11EdgeS003G009082F02LogArgument = q11EdgeS003G009082F02LogK := by
  have hBridge1 : q11EdgeS003G009082F02LogArgument = N3.frac (609361539053920739284796808166658686369623641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11756039630808650330045201361311710876441961 : Int) * 609361539053920739284796808166658686369623641 + (-280546543971563934592459414187413274475471390 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082F02LogArgument.num = (609361539053920739284796808166658686369623641 : Int) ∧ q11EdgeS003G009082F02LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (11756039630808650330045201361311710876441961) (-280546543971563934592459414187413274475471390) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 609361539053920739284796808166658686369623641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (609361539053920739284796808166658686369623641 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 609361539053920739284796808166658686369623641 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (609361539053920739284796808166658686369623641 : Int) * 1 * (408555574483757811965688804620249856400000000 : Int) = (609361539053920739284796808166658686369623641 : Int) * 25534723405234863247855550288765616025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082F02LogArgument / pow2z (4 : Int)) = N3.frac (609361539053920739284796808166658686369623641) (408555574483757811965688804620249856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (408555574483757811965688804620249856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408555574483757811965688804620249856399999999 rfl
  have hInt41 : (4 : Int) * 408555574483757811965688804620249856400000000 < (609361539053920739284796808166658686369623641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193862319226730969991635206018976633508870922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G009082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G009082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 609361539053920739284796808166658686369623641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G009082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G009082F02LogDown_exact : rdn (q11EdgeS003G009082F02LogArgument / pow2z q11EdgeS003G009082F02LogK) = q11EdgeS003G009082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogArgument = N3.frac (609361539053920739284796808166658686369623641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (817111148967515623931377609240499712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (609361539053920739284796808166658686369623641 : Int) * 1 * (817111148967515623931377609240499712800000000 : Int) = (609361539053920739284796808166658686369623641 : Int) * 25534723405234863247855550288765616025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F02LogArgument / pow2z q11EdgeS003G009082F02LogK) = N3.frac (609361539053920739284796808166658686369623641) (817111148967515623931377609240499712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (817111148967515623931377609240499712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819962007073 : Int) * 817111148967515623931377609240499712800000000 ≤ (609361539053920739284796808166658686369623641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135784408653993302039646876306684882001852416 rfl
  have hInt18 : (609361539053920739284796808166658686369623641 : Int) * 1099511627776 < ((819962007073 : Int)+1) * 817111148967515623931377609240499712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681326740313522321891730732933814830798147583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082F02LogArgument / pow2z q11EdgeS003G009082F02LogK)) = N3.frac (819962007073) 1099511627776 := root129_rdn_cert (819962007073 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F02LogDown = N3.frac (819962007073) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819962007073 : Int) * 1099511627776 = (819962007073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082F02LogArgument / pow2z q11EdgeS003G009082F02LogK)) = q11EdgeS003G009082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F02LogUp_exact : rup (q11EdgeS003G009082F02LogArgument / pow2z q11EdgeS003G009082F02LogK) = q11EdgeS003G009082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogArgument = N3.frac (609361539053920739284796808166658686369623641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (817111148967515623931377609240499712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (609361539053920739284796808166658686369623641 : Int) * 1 * (817111148967515623931377609240499712800000000 : Int) = (609361539053920739284796808166658686369623641 : Int) * 25534723405234863247855550288765616025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F02LogArgument / pow2z q11EdgeS003G009082F02LogK) = N3.frac (609361539053920739284796808166658686369623641) (817111148967515623931377609240499712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (817111148967515623931377609240499712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819962007074 : Int)-1) * 817111148967515623931377609240499712800000000 < (609361539053920739284796808166658686369623641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135784408653993302039646876306684882001852415 rfl
  have hInt18 : (609361539053920739284796808166658686369623641 : Int) * 1099511627776 ≤ (819962007074 : Int) * 817111148967515623931377609240499712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681326740313522321891730732933814830798147584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082F02LogArgument / pow2z q11EdgeS003G009082F02LogK)) = N3.frac (819962007074) 1099511627776 := root129_rup_cert (819962007074 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F02LogUp = N3.frac (409981003537) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819962007074 : Int) * 549755813888 = (409981003537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082F02LogArgument / pow2z q11EdgeS003G009082F02LogK)) = q11EdgeS003G009082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F02LogY_exact : logCoordinate q11EdgeS003G009082F02LogDown = q11EdgeS003G009082F02LogY := by
  have hBridge1 : q11EdgeS003G009082F02LogDown = N3.frac (819962007073) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819962007073 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-279549620703 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082F02LogDown - (1 : Rat)) = N3.frac (-279549620703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819962007073 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1919473634849 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082F02LogDown + (1 : Rat)) = N3.frac (1919473634849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-279549620703 : Int) * 1099511627776 * (1919473634849 : Int) = (-279549620703 : Int) * 1099511627776 * (1919473634849 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082F02LogDown - (1 : Rat)) / (q11EdgeS003G009082F02LogDown + (1 : Rat))) = N3.frac (-279549620703) (1919473634849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082F02LogDown = ((q11EdgeS003G009082F02LogDown - (1 : Rat)) / (q11EdgeS003G009082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082F02LogDown = N3.frac (-279549620703) (1919473634849) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt23 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-279549620703 : Int) * 1919473634849 = (-279549620703 : Int) * 1919473634849 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082F02LogDown = q11EdgeS003G009082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082F02LogH0 : Rat := ((263257885694608882163049339957491452944996646307827013351972035621232544921791608613064049557140469250651350708468825883402252 : Rat) / 261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385)
def q11EdgeS003G009082F02LogH1 : Rat := ((71861143568255453312599195075015417287466387375053233293783913520164927332258209322223296121922269089 : Rat) / 212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155)
def q11EdgeS003G009082F02LogH2 : Rat := ((3910414658644973841567403290968392446186184848054772624752738794346494176352 : Rat) / 19255448409241512505611407478709222628274800077028439066909636790657352184385)
def q11EdgeS003G009082F02LogH3 : Rat := ((151827261241912750488489534875917672040033719849655 : Rat) / 1045247963195317800373926621973839881763012140611277)
def q11EdgeS003G009082F02LogH4 : Rat := ((41231501297601474555708692 : Rat) / 364753524453162786538027299)
def q11EdgeS003G009082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F02LogP1 : Rat := ((78147990435191166214209 : Rat) / 3684379034880432187252801)
def q11EdgeS003G009082F02LogP2 : Rat := ((6107108409058730000184036730703285001273495681 : Rat) / 13574648872666464939921124960699219243675482345601)
def q11EdgeS003G009082F02LogP3 : Rat := ((477258249537797172201953357045965663277684051525575237148148282331329 : Rat) / 50014151712315616897691967477166812021492987213060880693271783871837278401)
def q11EdgeS003G009082F02LogP4 : Rat := ((37296773119995852236972453744207417584824159739018101304969709754616987081645961249525653761 : Rat) / 184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201)
def q11EdgeS003G009082F02LogP5 : Rat := ((2914667869044930850774158268910725793996986735724645885820901463757928805516194811563511556002276310461516092490049 : Rat) / 678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001)
def q11EdgeS003G009082F02LogP6 : Rat := ((227775436751882274733737265555276242571300556274464389051515979041081628453920797239819408871643780588496628084368216957669168363334906241 : Rat) / 2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801)
theorem q11EdgeS003G009082F02LogH6_exact : hsum (q11EdgeS003G009082F02LogY ^ 2) 6 0 = q11EdgeS003G009082F02LogH6 := by
  have hBridge1 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt2 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge6 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge8 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082F02LogH5_exact : hsum (q11EdgeS003G009082F02LogY ^ 2) 5 1 = q11EdgeS003G009082F02LogH5 := by
  have hBridge1 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt2 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge6 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge8 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78147990435191166214209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3684379034880432187252801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH6)) = q11EdgeS003G009082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 5 0 q11EdgeS003G009082F02LogH6 q11EdgeS003G009082F02LogH5 q11EdgeS003G009082F02LogH6_exact hBridge32
theorem q11EdgeS003G009082F02LogH4_exact : hsum (q11EdgeS003G009082F02LogY ^ 2) 4 2 = q11EdgeS003G009082F02LogH4 := by
  have hBridge1 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt2 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge6 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge8 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogH4 = N3.frac (41231501297601474555708692) (364753524453162786538027299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40528169383684754059780811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78147990435191166214209 : Int) * (1 : Int) * (40528169383684754059780811 : Int) = (78147990435191166214209 : Int) * 3684379034880432187252801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH5) = N3.frac (78147990435191166214209) (40528169383684754059780811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40528169383684754059780811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364753524453162786538027299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40528169383684754059780811 + (78147990435191166214209 : Int) * 9) * (364753524453162786538027299 : Int) = (41231501297601474555708692 : Int) * 9 * 40528169383684754059780811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH5)) = N3.frac (41231501297601474555708692) (364753524453162786538027299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364753524453162786538027299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364753524453162786538027299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41231501297601474555708692 : Int) * 364753524453162786538027299 = (41231501297601474555708692 : Int) * 364753524453162786538027299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH5)) = q11EdgeS003G009082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 4 1 q11EdgeS003G009082F02LogH5 q11EdgeS003G009082F02LogH4 q11EdgeS003G009082F02LogH5_exact hBridge32
theorem q11EdgeS003G009082F02LogH3_exact : hsum (q11EdgeS003G009082F02LogY ^ 2) 3 3 = q11EdgeS003G009082F02LogH3 := by
  have hBridge1 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt2 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge6 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge8 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogH3 = N3.frac (151827261241912750488489534875917672040033719849655) (1045247963195317800373926621973839881763012140611277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F02LogH4 = N3.frac (41231501297601474555708692) (364753524453162786538027299) := rfl
  have hInt19 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364753524453162786538027299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149321137599331114339132374567691411680430305801611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78147990435191166214209 : Int) * (41231501297601474555708692 : Int) * (149321137599331114339132374567691411680430305801611 : Int) = (358017663225948021336737186889465765657630578292 : Int) * 3684379034880432187252801 * 364753524453162786538027299 := rfl
  have hBridge23 : ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH4) = N3.frac (358017663225948021336737186889465765657630578292) (149321137599331114339132374567691411680430305801611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149321137599331114339132374567691411680430305801611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1045247963195317800373926621973839881763012140611277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149321137599331114339132374567691411680430305801611 + (358017663225948021336737186889465765657630578292 : Int) * 7) * (1045247963195317800373926621973839881763012140611277 : Int) = (151827261241912750488489534875917672040033719849655 : Int) * 7 * 149321137599331114339132374567691411680430305801611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH4)) = N3.frac (151827261241912750488489534875917672040033719849655) (1045247963195317800373926621973839881763012140611277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1045247963195317800373926621973839881763012140611277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1045247963195317800373926621973839881763012140611277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151827261241912750488489534875917672040033719849655 : Int) * 1045247963195317800373926621973839881763012140611277 = (151827261241912750488489534875917672040033719849655 : Int) * 1045247963195317800373926621973839881763012140611277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH4)) = q11EdgeS003G009082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 3 2 q11EdgeS003G009082F02LogH4 q11EdgeS003G009082F02LogH3 q11EdgeS003G009082F02LogH4_exact hBridge32
theorem q11EdgeS003G009082F02LogH2_exact : hsum (q11EdgeS003G009082F02LogY ^ 2) 2 4 = q11EdgeS003G009082F02LogH2 := by
  have hBridge1 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt2 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge6 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge8 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogH2 = N3.frac (3910414658644973841567403290968392446186184848054772624752738794346494176352) (19255448409241512505611407478709222628274800077028439066909636790657352184385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F02LogH3 = N3.frac (151827261241912750488489534875917672040033719849655) (1045247963195317800373926621973839881763012140611277) := rfl
  have hInt19 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1045247963195317800373926621973839881763012140611277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3851089681848302501122281495741844525654960015405687813381927358131470436877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78147990435191166214209 : Int) * (151827261241912750488489534875917672040033719849655 : Int) * (3851089681848302501122281495741844525654960015405687813381927358131470436877 : Int) = (11864995359334268089024359045309584106244966529816962274162287243004747895 : Int) * 3684379034880432187252801 * 1045247963195317800373926621973839881763012140611277 := rfl
  have hBridge23 : ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH3) = N3.frac (11864995359334268089024359045309584106244966529816962274162287243004747895) (3851089681848302501122281495741844525654960015405687813381927358131470436877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3851089681848302501122281495741844525654960015405687813381927358131470436877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19255448409241512505611407478709222628274800077028439066909636790657352184385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3851089681848302501122281495741844525654960015405687813381927358131470436877 + (11864995359334268089024359045309584106244966529816962274162287243004747895 : Int) * 5) * (19255448409241512505611407478709222628274800077028439066909636790657352184385 : Int) = (3910414658644973841567403290968392446186184848054772624752738794346494176352 : Int) * 5 * 3851089681848302501122281495741844525654960015405687813381927358131470436877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH3)) = N3.frac (3910414658644973841567403290968392446186184848054772624752738794346494176352) (19255448409241512505611407478709222628274800077028439066909636790657352184385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19255448409241512505611407478709222628274800077028439066909636790657352184385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19255448409241512505611407478709222628274800077028439066909636790657352184385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3910414658644973841567403290968392446186184848054772624752738794346494176352 : Int) * 19255448409241512505611407478709222628274800077028439066909636790657352184385 = (3910414658644973841567403290968392446186184848054772624752738794346494176352 : Int) * 19255448409241512505611407478709222628274800077028439066909636790657352184385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH3)) = q11EdgeS003G009082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 2 3 q11EdgeS003G009082F02LogH3 q11EdgeS003G009082F02LogH2 q11EdgeS003G009082F02LogH3_exact hBridge32
theorem q11EdgeS003G009082F02LogH1_exact : hsum (q11EdgeS003G009082F02LogY ^ 2) 1 5 = q11EdgeS003G009082F02LogH1 := by
  have hBridge1 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt2 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge6 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge8 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogH1 = N3.frac (71861143568255453312599195075015417287466387375053233293783913520164927332258209322223296121922269089) (212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F02LogH2 = N3.frac (3910414658644973841567403290968392446186184848054772624752738794346494176352) (19255448409241512505611407478709222628274800077028439066909636790657352184385) := rfl
  have hInt19 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19255448409241512505611407478709222628274800077028439066909636790657352184385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70944370426231197077605449545595026095613235232052206378324803767201352741630133025732282089559712385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78147990435191166214209 : Int) * (3910414658644973841567403290968392446186184848054772624752738794346494176352 : Int) * (70944370426231197077605449545595026095613235232052206378324803767201352741630133025732282089559712385 : Int) = (305591047341418744997915176473463730617717381000342305153036584321191530209358765497004677454185568 : Int) * 3684379034880432187252801 * 19255448409241512505611407478709222628274800077028439066909636790657352184385 := rfl
  have hBridge23 : ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH2) = N3.frac (305591047341418744997915176473463730617717381000342305153036584321191530209358765497004677454185568) (70944370426231197077605449545595026095613235232052206378324803767201352741630133025732282089559712385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70944370426231197077605449545595026095613235232052206378324803767201352741630133025732282089559712385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70944370426231197077605449545595026095613235232052206378324803767201352741630133025732282089559712385 + (305591047341418744997915176473463730617717381000342305153036584321191530209358765497004677454185568 : Int) * 3) * (212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155 : Int) = (71861143568255453312599195075015417287466387375053233293783913520164927332258209322223296121922269089 : Int) * 3 * 70944370426231197077605449545595026095613235232052206378324803767201352741630133025732282089559712385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH2)) = N3.frac (71861143568255453312599195075015417287466387375053233293783913520164927332258209322223296121922269089) (212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71861143568255453312599195075015417287466387375053233293783913520164927332258209322223296121922269089 : Int) * 212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155 = (71861143568255453312599195075015417287466387375053233293783913520164927332258209322223296121922269089 : Int) * 212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH2)) = q11EdgeS003G009082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 1 4 q11EdgeS003G009082F02LogH2 q11EdgeS003G009082F02LogH1 q11EdgeS003G009082F02LogH2_exact hBridge32
theorem q11EdgeS003G009082F02LogH0_exact : hsum (q11EdgeS003G009082F02LogY ^ 2) 0 6 = q11EdgeS003G009082F02LogH0 := by
  have hBridge1 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt2 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge6 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge8 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F02LogH0 = N3.frac (263257885694608882163049339957491452944996646307827013351972035621232544921791608613064049557140469250651350708468825883402252) (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F02LogH1 = N3.frac (71861143568255453312599195075015417287466387375053233293783913520164927332258209322223296121922269089) (212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155) := rfl
  have hInt19 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78147990435191166214209 : Int) * (71861143568255453312599195075015417287466387375053233293783913520164927332258209322223296121922269089 : Int) * (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 : Int) = (1871934653411308785958087928770464224674242753684939384732758539449777822341312929600913790009714992637080531729505037761867 : Int) * 3684379034880432187252801 * 212833111278693591232816348636785078286839705696156619134974411301604058224890399077196846268679137155 := rfl
  have hBridge23 : ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH1) = N3.frac (1871934653411308785958087928770464224674242753684939384732758539449777822341312929600913790009714992637080531729505037761867) (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 + (1871934653411308785958087928770464224674242753684939384732758539449777822341312929600913790009714992637080531729505037761867 : Int) * 1) * (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 : Int) = (263257885694608882163049339957491452944996646307827013351972035621232544921791608613064049557140469250651350708468825883402252 : Int) * 1 * 261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH1)) = N3.frac (263257885694608882163049339957491452944996646307827013351972035621232544921791608613064049557140469250651350708468825883402252) (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (263257885694608882163049339957491452944996646307827013351972035621232544921791608613064049557140469250651350708468825883402252 : Int) * 261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 = (263257885694608882163049339957491452944996646307827013351972035621232544921791608613064049557140469250651350708468825883402252 : Int) * 261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F02LogY ^ 2) * q11EdgeS003G009082F02LogH1)) = q11EdgeS003G009082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 0 5 q11EdgeS003G009082F02LogH1 q11EdgeS003G009082F02LogH0 q11EdgeS003G009082F02LogH1_exact hBridge32
theorem q11EdgeS003G009082F02LogP0_exact : (q11EdgeS003G009082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F02LogP0 := by
  have hBridge1 : q11EdgeS003G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082F02LogP1_exact : (q11EdgeS003G009082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F02LogP1 := by
  have hBridge1 : q11EdgeS003G009082F02LogP1 = N3.frac (78147990435191166214209) (3684379034880432187252801) := rfl
  have hBridge2 : q11EdgeS003G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt4 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge8 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge10 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78147990435191166214209 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1 * 3684379034880432187252801 := rfl
  have hBridge15 : (q11EdgeS003G009082F02LogP0 * (q11EdgeS003G009082F02LogY ^ 2)) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78147990435191166214209 : Int) * 3684379034880432187252801 = (78147990435191166214209 : Int) * 3684379034880432187252801 := rfl
  have hBridge19 : (q11EdgeS003G009082F02LogP0 * (q11EdgeS003G009082F02LogY ^ 2)) = q11EdgeS003G009082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 0 q11EdgeS003G009082F02LogP0 q11EdgeS003G009082F02LogP1 q11EdgeS003G009082F02LogP0_exact hBridge19
theorem q11EdgeS003G009082F02LogP2_exact : (q11EdgeS003G009082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F02LogP2 := by
  have hBridge1 : q11EdgeS003G009082F02LogP2 = N3.frac (6107108409058730000184036730703285001273495681) (13574648872666464939921124960699219243675482345601) := rfl
  have hBridge2 : q11EdgeS003G009082F02LogP1 = N3.frac (78147990435191166214209) (3684379034880432187252801) := rfl
  have hBridge3 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt4 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge8 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge10 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge9.trans hBridge8
  have hInt11 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13574648872666464939921124960699219243675482345601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78147990435191166214209 : Int) * (78147990435191166214209 : Int) * (13574648872666464939921124960699219243675482345601 : Int) = (6107108409058730000184036730703285001273495681 : Int) * 3684379034880432187252801 * 3684379034880432187252801 := rfl
  have hBridge15 : (q11EdgeS003G009082F02LogP1 * (q11EdgeS003G009082F02LogY ^ 2)) = N3.frac (6107108409058730000184036730703285001273495681) (13574648872666464939921124960699219243675482345601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13574648872666464939921124960699219243675482345601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13574648872666464939921124960699219243675482345601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6107108409058730000184036730703285001273495681 : Int) * 13574648872666464939921124960699219243675482345601 = (6107108409058730000184036730703285001273495681 : Int) * 13574648872666464939921124960699219243675482345601 := rfl
  have hBridge19 : (q11EdgeS003G009082F02LogP1 * (q11EdgeS003G009082F02LogY ^ 2)) = q11EdgeS003G009082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 1 q11EdgeS003G009082F02LogP1 q11EdgeS003G009082F02LogP2 q11EdgeS003G009082F02LogP1_exact hBridge19
theorem q11EdgeS003G009082F02LogP3_exact : (q11EdgeS003G009082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F02LogP3 := by
  have hBridge1 : q11EdgeS003G009082F02LogP3 = N3.frac (477258249537797172201953357045965663277684051525575237148148282331329) (50014151712315616897691967477166812021492987213060880693271783871837278401) := rfl
  have hBridge2 : q11EdgeS003G009082F02LogP2 = N3.frac (6107108409058730000184036730703285001273495681) (13574648872666464939921124960699219243675482345601) := rfl
  have hBridge3 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt4 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge8 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge10 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge9.trans hBridge8
  have hInt11 : (13574648872666464939921124960699219243675482345601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50014151712315616897691967477166812021492987213060880693271783871837278401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6107108409058730000184036730703285001273495681 : Int) * (78147990435191166214209 : Int) * (50014151712315616897691967477166812021492987213060880693271783871837278401 : Int) = (477258249537797172201953357045965663277684051525575237148148282331329 : Int) * 13574648872666464939921124960699219243675482345601 * 3684379034880432187252801 := rfl
  have hBridge15 : (q11EdgeS003G009082F02LogP2 * (q11EdgeS003G009082F02LogY ^ 2)) = N3.frac (477258249537797172201953357045965663277684051525575237148148282331329) (50014151712315616897691967477166812021492987213060880693271783871837278401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50014151712315616897691967477166812021492987213060880693271783871837278401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50014151712315616897691967477166812021492987213060880693271783871837278401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (477258249537797172201953357045965663277684051525575237148148282331329 : Int) * 50014151712315616897691967477166812021492987213060880693271783871837278401 = (477258249537797172201953357045965663277684051525575237148148282331329 : Int) * 50014151712315616897691967477166812021492987213060880693271783871837278401 := rfl
  have hBridge19 : (q11EdgeS003G009082F02LogP2 * (q11EdgeS003G009082F02LogY ^ 2)) = q11EdgeS003G009082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 2 q11EdgeS003G009082F02LogP2 q11EdgeS003G009082F02LogP3 q11EdgeS003G009082F02LogP2_exact hBridge19
theorem q11EdgeS003G009082F02LogP4_exact : (q11EdgeS003G009082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F02LogP4 := by
  have hBridge1 : q11EdgeS003G009082F02LogP4 = N3.frac (37296773119995852236972453744207417584824159739018101304969709754616987081645961249525653761) (184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201) := rfl
  have hBridge2 : q11EdgeS003G009082F02LogP3 = N3.frac (477258249537797172201953357045965663277684051525575237148148282331329) (50014151712315616897691967477166812021492987213060880693271783871837278401) := rfl
  have hBridge3 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt4 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge8 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge10 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge9.trans hBridge8
  have hInt11 : (50014151712315616897691967477166812021492987213060880693271783871837278401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (477258249537797172201953357045965663277684051525575237148148282331329 : Int) * (78147990435191166214209 : Int) * (184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201 : Int) = (37296773119995852236972453744207417584824159739018101304969709754616987081645961249525653761 : Int) * 50014151712315616897691967477166812021492987213060880693271783871837278401 * 3684379034880432187252801 := rfl
  have hBridge15 : (q11EdgeS003G009082F02LogP3 * (q11EdgeS003G009082F02LogY ^ 2)) = N3.frac (37296773119995852236972453744207417584824159739018101304969709754616987081645961249525653761) (184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37296773119995852236972453744207417584824159739018101304969709754616987081645961249525653761 : Int) * 184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201 = (37296773119995852236972453744207417584824159739018101304969709754616987081645961249525653761 : Int) * 184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201 := rfl
  have hBridge19 : (q11EdgeS003G009082F02LogP3 * (q11EdgeS003G009082F02LogY ^ 2)) = q11EdgeS003G009082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 3 q11EdgeS003G009082F02LogP3 q11EdgeS003G009082F02LogP4 q11EdgeS003G009082F02LogP3_exact hBridge19
theorem q11EdgeS003G009082F02LogP5_exact : (q11EdgeS003G009082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F02LogP5 := by
  have hBridge1 : q11EdgeS003G009082F02LogP5 = N3.frac (2914667869044930850774158268910725793996986735724645885820901463757928805516194811563511556002276310461516092490049) (678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001) := rfl
  have hBridge2 : q11EdgeS003G009082F02LogP4 = N3.frac (37296773119995852236972453744207417584824159739018101304969709754616987081645961249525653761) (184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201) := rfl
  have hBridge3 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt4 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge8 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge10 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge9.trans hBridge8
  have hInt11 : (184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37296773119995852236972453744207417584824159739018101304969709754616987081645961249525653761 : Int) * (78147990435191166214209 : Int) * (678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001 : Int) = (2914667869044930850774158268910725793996986735724645885820901463757928805516194811563511556002276310461516092490049 : Int) * 184271092016184927474299868949597470378216195407927808774869620174548968160078267599304628804051201 * 3684379034880432187252801 := rfl
  have hBridge15 : (q11EdgeS003G009082F02LogP4 * (q11EdgeS003G009082F02LogY ^ 2)) = N3.frac (2914667869044930850774158268910725793996986735724645885820901463757928805516194811563511556002276310461516092490049) (678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2914667869044930850774158268910725793996986735724645885820901463757928805516194811563511556002276310461516092490049 : Int) * 678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001 = (2914667869044930850774158268910725793996986735724645885820901463757928805516194811563511556002276310461516092490049 : Int) * 678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001 := rfl
  have hBridge19 : (q11EdgeS003G009082F02LogP4 * (q11EdgeS003G009082F02LogY ^ 2)) = q11EdgeS003G009082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 4 q11EdgeS003G009082F02LogP4 q11EdgeS003G009082F02LogP5 q11EdgeS003G009082F02LogP4_exact hBridge19
theorem q11EdgeS003G009082F02LogP6_exact : (q11EdgeS003G009082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F02LogP6 := by
  have hBridge1 : q11EdgeS003G009082F02LogP6 = N3.frac (227775436751882274733737265555276242571300556274464389051515979041081628453920797239819408871643780588496628084368216957669168363334906241) (2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801) := rfl
  have hBridge2 : q11EdgeS003G009082F02LogP5 = N3.frac (2914667869044930850774158268910725793996986735724645885820901463757928805516194811563511556002276310461516092490049) (678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001) := rfl
  have hBridge3 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hInt4 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge8 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge10 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge9.trans hBridge8
  have hInt11 : (678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2914667869044930850774158268910725793996986735724645885820901463757928805516194811563511556002276310461516092490049 : Int) * (78147990435191166214209 : Int) * (2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801 : Int) = (227775436751882274733737265555276242571300556274464389051515979041081628453920797239819408871643780588496628084368216957669168363334906241 : Int) * 678924548158954736044392862412262308364473775465304088226595524887747447011559209567436716278261699371465636822699534664001 * 3684379034880432187252801 := rfl
  have hBridge15 : (q11EdgeS003G009082F02LogP5 * (q11EdgeS003G009082F02LogY ^ 2)) = N3.frac (227775436751882274733737265555276242571300556274464389051515979041081628453920797239819408871643780588496628084368216957669168363334906241) (2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227775436751882274733737265555276242571300556274464389051515979041081628453920797239819408871643780588496628084368216957669168363334906241 : Int) * 2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801 = (227775436751882274733737265555276242571300556274464389051515979041081628453920797239819408871643780588496628084368216957669168363334906241 : Int) * 2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801 := rfl
  have hBridge19 : (q11EdgeS003G009082F02LogP5 * (q11EdgeS003G009082F02LogY ^ 2)) = q11EdgeS003G009082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02LogY ^ 2) 5 q11EdgeS003G009082F02LogP5 q11EdgeS003G009082F02LogP6 q11EdgeS003G009082F02LogP5_exact hBridge19
def q11EdgeS003G009082F02LogPositive : QI := ⟨((872015119353 : Rat) / 274877906944), ((1744030238737 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082F02LogPositive_exact : logPos q11EdgeS003G009082F02LogArgument q11EdgeS003G009082F02LogK = q11EdgeS003G009082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082F02LogArgument q11EdgeS003G009082F02LogK q11EdgeS003G009082F02LogDown q11EdgeS003G009082F02LogUp q11EdgeS003G009082F02LogY q11EdgeS003G009082F02LogH0 q11EdgeS003G009082F02LogP6 q11EdgeS003G009082F02LogPositive
    q11EdgeS003G009082F02LogDown_exact q11EdgeS003G009082F02LogUp_exact q11EdgeS003G009082F02LogY_exact q11EdgeS003G009082F02LogH0_exact q11EdgeS003G009082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F02LogDown = N3.frac (819962007073) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082F02LogUp = N3.frac (409981003537) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082F02LogY = N3.frac (-279549620703) (1919473634849) := rfl
  have hBridge7 : q11EdgeS003G009082F02LogH0 = N3.frac (263257885694608882163049339957491452944996646307827013351972035621232544921791608613064049557140469250651350708468825883402252) (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385) := rfl
  have hBridge8 : q11EdgeS003G009082F02LogP6 = N3.frac (227775436751882274733737265555276242571300556274464389051515979041081628453920797239819408871643780588496628084368216957669168363334906241) (2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819962007073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819962007072 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1919473634849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1919473634848 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-279549620703 : Int) * 1 < (0 : Int) * 1919473634849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279549620702 rfl
  have hBridge16 : q11EdgeS003G009082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082F02LogY) = N3.frac (279549620703) (1919473634849) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-279549620703) (1919473634849))
  have hInt18 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-279549620703 : Int) * (263257885694608882163049339957491452944996646307827013351972035621232544921791608613064049557140469250651350708468825883402252 : Int) * (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 : Int) = (-73593642093001642700615265186991237814138184796960086962681099194978362906246252986990282944343813304311019726247090605604848449776023156 : Int) * 1919473634849 * 261385951041197573377091252028720988720322403554142073967239277081782767099450295683463135767130754258014270176739320845640385 := rfl
  have hBridge22 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0) = N3.frac (-73593642093001642700615265186991237814138184796960086962681099194978362906246252986990282944343813304311019726247090605604848449776023156) (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73593642093001642700615265186991237814138184796960086962681099194978362906246252986990282944343813304311019726247090605604848449776023156 : Int) * (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 : Int) = (-147187284186003285401230530373982475628276369593920173925362198389956725812492505973980565888687626608622039452494181211209696899552046312 : Int) * 1 * 501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) = N3.frac (-147187284186003285401230530373982475628276369593920173925362198389956725812492505973980565888687626608622039452494181211209696899552046312) (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4801400855405109808507466981153057104459150526473184402795962832331912880219959417755358415873347842914343469864935153279830690322642025889088750150295092998049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (279549620703 : Int) * (227775436751882274733737265555276242571300556274464389051515979041081628453920797239819408871643780588496628084368216957669168363334906241 : Int) * (4801400855405109808507466981153057104459150526473184402795962832331912880219959417755358415873347842914343469864935153279830690322642025889088750150295092998049 : Int) = (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423 : Int) * 1919473634849 * 2501415371502523153752173302119690366614086768548874340150466749023428685605518696943077178088852726964264988008829392683564485957557975662781116801 := rfl
  have hBridge32 : ((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) = N3.frac (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423) (4801400855405109808507466981153057104459150526473184402795962832331912880219959417755358415873347842914343469864935153279830690322642025889088750150295092998049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1919473634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-279549620703 : Int) * (-279549620703 : Int) * (3684379034880432187252801 : Int) = (78147990435191166214209 : Int) * 1919473634849 * 1919473634849 := rfl
  have hBridge37 : (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) = N3.frac (78147990435191166214209) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082F02LogY ^ 2) = (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogY) := pow_two q11EdgeS003G009082F02LogY
  have hBridge39 : (q11EdgeS003G009082F02LogY ^ 2) = N3.frac (78147990435191166214209) (3684379034880432187252801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3684379034880432187252801 - (78147990435191166214209 : Int) * 1) * (3684379034880432187252801 : Int) = (3606231044445241021038592 : Int) * 1 * 3684379034880432187252801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2)) = N3.frac (3606231044445241021038592) (3684379034880432187252801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4801400855405109808507466981153057104459150526473184402795962832331912880219959417755358415873347842914343469864935153279830690322642025889088750150295092998049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3684379034880432187252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4699560131480815174256294419461771797998415690173768728196951887571468629143665304533994075512781835595009455237233986780218484256668393862675828131853508804608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3606231044445241021038592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423 : Int) * 3684379034880432187252801 * (4699560131480815174256294419461771797998415690173768728196951887571468629143665304533994075512781835595009455237233986780218484256668393862675828131853508804608 : Int) = (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423 : Int) * 4801400855405109808507466981153057104459150526473184402795962832331912880219959417755358415873347842914343469864935153279830690322642025889088750150295092998049 * (3606231044445241021038592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))) = N3.frac (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423) (4699560131480815174256294419461771797998415690173768728196951887571468629143665304533994075512781835595009455237233986780218484256668393862675828131853508804608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4699560131480815174256294419461771797998415690173768728196951887571468629143665304533994075512781835595009455237233986780218484256668393862675828131853508804608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423 : Int) * (2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304 : Int) = (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423 : Int) * 1 * 4699560131480815174256294419461771797998415690173768728196951887571468629143665304533994075512781835595009455237233986780218484256668393862675828131853508804608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2)))) = N3.frac (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423) (2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G009082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G009082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G009082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409981003537 : Int) * 1099511627776 - (819962007073 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G009082F02LogUp - q11EdgeS003G009082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819962007073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819962007073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819962007073 : Int) = (1 : Int) * 1099511627776 * (819962007073 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082F02LogUp - q11EdgeS003G009082F02LogDown) / q11EdgeS003G009082F02LogDown) = N3.frac (1) (819962007073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-147187284186003285401230530373982475628276369593920173925362198389956725812492505973980565888687626608622039452494181211209696899552046312 : Int) * 2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304 - (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423 : Int) * 501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865) * (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) = (-24126879710371751283902666459079607720397703571748462483131394210986079525368326194191365993070920290270824038840382284447315817713206121712479388584182845635837 : Int) * 501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 * 2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) = N3.frac (-24126879710371751283902666459079607720397703571748462483131394210986079525368326194191365993070920290270824038840382284447315817713206121712479388584182845635837) (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24126879710371751283902666459079607720397703571748462483131394210986079525368326194191365993070920290270824038840382284447315817713206121712479388584182845635837 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640) * (1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 : Int) = (4976334001594836782423795697214505176646401750391698978703924183948679666431806859279740958798525995998051517912053526830494394463486111465464482524056661055629126040285473463 : Int) * 82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) + ((q11EdgeS003G009082F02LogK : Rat) * L2.lo)) = N3.frac (4976334001594836782423795697214505176646401750391698978703924183948679666431806859279740958798525995998051517912053526830494394463486111465464482524056661055629126040285473463) (1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-147187284186003285401230530373982475628276369593920173925362198389956725812492505973980565888687626608622039452494181211209696899552046312 : Int) * 2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304 + (63674536949448856223125092903633860291194091939939426723831917868078066889155131181594885078285692075643186505979592533904828622927720331831617507423 : Int) * 501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865) * (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) = (-24126879705914533697441246523460851217143333351364876047335634340317845274602861511950506810359278334790825593545359229028744340339868118107538965355969620116227 : Int) * 501723441543510262316083737678329421563454373025237323087660192925888629405391067725344799951230048895085635165057761834324986251057776865 * 2349780065740407587128147209730885898999207845086884364098475943785734314571832652266997037756390917797504727618616993390109242128334196931337914065926754402304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) = N3.frac (-24126879705914533697441246523460851217143333351364876047335634340317845274602861511950506810359278334790825593545359229028744340339868118107538965355969620116227) (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819962007073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24126879705914533697441246523460851217143333351364876047335634340317845274602861511950506810359278334790825593545359229028744340339868118107538965355969620116227 : Int) * 819962007073 + (1 : Int) * 82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640) * (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) = (-24126879705814233559640358932470284311281474775840587641415909941292968531864115692487086600929361149575328496004617469580153881039591392059704536984576902988547 : Int) * 82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 * 819962007073 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) + ((q11EdgeS003G009082F02LogUp - q11EdgeS003G009082F02LogDown) / q11EdgeS003G009082F02LogDown)) = N3.frac (-24126879705814233559640358932470284311281474775840587641415909941292968531864115692487086600929361149575328496004617469580153881039591392059704536984576902988547) (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24126879705814233559640358932470284311281474775840587641415909941292968531864115692487086600929361149575328496004617469580153881039591392059704536984576902988547 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640) * (1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 : Int) = (4976334001681764534435543420567202448696566060038511033796551626167141957333399949181985200459438125492570179877292731723258014153558604131633534056269193616173600355195163977 : Int) * 82242302300914265549485152340581006464972274578040952743446658032500701010014142829344896321473682122912665466651594768653823474491696892596826992307436404080640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) + ((q11EdgeS003G009082F02LogUp - q11EdgeS003G009082F02LogDown) / q11EdgeS003G009082F02LogDown)) + ((q11EdgeS003G009082F02LogK : Rat) * L2.hi)) = N3.frac (4976334001681764534435543420567202448696566060038511033796551626167141957333399949181985200459438125492570179877292731723258014153558604131633534056269193616173600355195163977) (1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3488060477412 : Int) * 1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 ≤ (4976334001594836782423795697214505176646401750391698978703924183948679666431806859279740958798525995998051517912053526830494394463486111465464482524056661055629126040285473463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1096800544737510271907420671440374024909371937774618306010450987824477959834762184776570643035888288163384573575137153376055941168727366016653059669377906710550279029981708288 rfl
  have hInt115 : (4976334001594836782423795697214505176646401750391698978703924183948679666431806859279740958798525995998051517912053526830494394463486111465464482524056661055629126040285473463 : Int) * 1099511627776 < ((3488060477412 : Int)+1) * 1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471846883792501201738460072360380645519328978096829309488028054848646372784220947191830242001985592659992377006443862566590533182997199348124066496153946089449720970018291711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) + ((q11EdgeS003G009082F02LogK : Rat) * L2.lo))) = N3.frac (3488060477412) 1099511627776 := root129_rdn_cert (3488060477412 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3488060477474 : Int)-1) * 1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 < (4976334001681764534435543420567202448696566060038511033796551626167141957333399949181985200459438125492570179877292731723258014153558604131633534056269193616173600355195163977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987381517752008357695001051625207956784238413650903210952087453648546580086865998816325989146295644947047888953206189500032044534884894942276938003591112739126522514507825151 rfl
  have hInt119 : (4976334001681764534435543420567202448696566060038511033796551626167141957333399949181985200459438125492570179877292731723258014153558604131633534056269193616173600355195163977 : Int) * 1099511627776 ≤ (3488060477474 : Int) * 1568647428530011473645880743800754670428700915871447615498479042673124332618983131968400885037873880823376950581581015942646474351724565364777126165531852800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581265910778003115950879692175546713644462502220544404546391589024577752532117133152074895891578235876329061628374826442614429816839670422500188161940740060873477485492174848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) + ((q11EdgeS003G009082F02LogUp - q11EdgeS003G009082F02LogDown) / q11EdgeS003G009082F02LogDown)) + ((q11EdgeS003G009082F02LogK : Rat) * L2.hi))) = N3.frac (3488060477474) 1099511627776 := root129_rup_cert (3488060477474 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082F02LogPositive.lo = N3.frac (872015119353) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G009082F02LogPositive.hi = N3.frac (1744030238737) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3488060477412 : Int) * 274877906944 = (872015119353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) + ((q11EdgeS003G009082F02LogK : Rat) * L2.lo))) = q11EdgeS003G009082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3488060477474 : Int) * 549755813888 = (1744030238737 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082F02LogY * q11EdgeS003G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F02LogY) * q11EdgeS003G009082F02LogP6) / ((1 : Rat) - (q11EdgeS003G009082F02LogY ^ 2))))) + ((q11EdgeS003G009082F02LogUp - q11EdgeS003G009082F02LogDown) / q11EdgeS003G009082F02LogDown)) + ((q11EdgeS003G009082F02LogK : Rat) * L2.hi))) = q11EdgeS003G009082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082F02LogValue : QI := ⟨((872015119353 : Rat) / 274877906944), ((1744030238737 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082F02LogValue_exact : logI q11EdgeS003G009082F02LogArgument = q11EdgeS003G009082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082F02LogArgument q11EdgeS003G009082F02LogK q11EdgeS003G009082F02LogPositive q11EdgeS003G009082F02LogValue q11EdgeS003G009082F02LogK_exact q11EdgeS003G009082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F02LogArgument = N3.frac (609361539053920739284796808166658686369623641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (609361539053920739284796808166658686369623641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 609361539053920739284796808166658686369623640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F02LogPositive.lo = N3.frac (872015119353) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G009082F02LogPositive.hi = N3.frac (1744030238737) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G009082F02LogValue.lo = N3.frac (872015119353) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G009082F02LogValue.hi = N3.frac (1744030238737) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (872015119353 : Int) * 274877906944 = (872015119353 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G009082F02LogPositive.lo = q11EdgeS003G009082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1744030238737 : Int) * 549755813888 = (1744030238737 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G009082F02LogPositive.hi = q11EdgeS003G009082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082F02AtanMagnitude : Rat := ((24656984520235721939621 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082F02AtanReduced : Rat := ((1180954454150000000000 : Rat) / 24656984520235721939621)
def q11EdgeS003G009082F02AtanRatio : Rat := ((1180954454150000000000 : Rat) / 24656984520235721939621)
def q11EdgeS003G009082F02AtanDown : Rat := ((26330737101 : Rat) / 549755813888)
def q11EdgeS003G009082F02AtanUp : Rat := ((52661474203 : Rat) / 1099511627776)
def q11EdgeS003G009082F02AtanIndex : Nat := 0
theorem q11EdgeS003G009082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082F02AtanArgument = q11EdgeS003G009082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082F02AtanArgument = N3.frac (24656984520235721939621) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (24656984520235721939621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24656984520235721939621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082F02AtanMagnitude = N3.frac (24656984520235721939621) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24656984520235721939621 : Int) * 1180954454150000000000 = (24656984520235721939621 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082F02AtanArgument = q11EdgeS003G009082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082F02AtanMagnitude = q11EdgeS003G009082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G009082F02AtanMagnitude = N3.frac (24656984520235721939621) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (24656984520235721939621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23476030066085721939620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (24656984520235721939621 : Int) = (1180954454150000000000 : Int) * 1 * (24656984520235721939621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082F02AtanMagnitude) = N3.frac (1180954454150000000000) (24656984520235721939621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082F02AtanReduced = N3.frac (1180954454150000000000) (24656984520235721939621) := rfl
  have hInt14 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 24656984520235721939621 = (1180954454150000000000 : Int) * 24656984520235721939621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082F02AtanMagnitude) = q11EdgeS003G009082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082F02AtanIndex_exact : atIdx q11EdgeS003G009082F02AtanReduced = q11EdgeS003G009082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G009082F02AtanReduced = N3.frac (1180954454150000000000) (24656984520235721939621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24656984520235721939621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24656984520235721939620 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1180954454150000000000 : Int) * 8 < (1 : Int) * 24656984520235721939621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15209348887035721939620 rfl
  have hBridge13 : q11EdgeS003G009082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082F02AtanIndex]
theorem q11EdgeS003G009082F02AtanRatio_exact : (q11EdgeS003G009082F02AtanReduced - (q11EdgeS003G009082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082F02AtanReduced * ((q11EdgeS003G009082F02AtanIndex : Rat) / 4)) = q11EdgeS003G009082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G009082F02AtanReduced = N3.frac (1180954454150000000000) (24656984520235721939621) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 1 - (0 : Int) * 24656984520235721939621) * (24656984520235721939621 : Int) = (1180954454150000000000 : Int) * 24656984520235721939621 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082F02AtanReduced - ((q11EdgeS003G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1180954454150000000000) (24656984520235721939621) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24656984520235721939621 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082F02AtanReduced * ((q11EdgeS003G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082F02AtanReduced * ((q11EdgeS003G009082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1180954454150000000000 : Int) * 1 * (24656984520235721939621 : Int) = (1180954454150000000000 : Int) * 24656984520235721939621 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F02AtanReduced - ((q11EdgeS003G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F02AtanReduced * ((q11EdgeS003G009082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1180954454150000000000) (24656984520235721939621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082F02AtanRatio = N3.frac (1180954454150000000000) (24656984520235721939621) := rfl
  have hInt35 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24656984520235721939621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1180954454150000000000 : Int) * 24656984520235721939621 = (1180954454150000000000 : Int) * 24656984520235721939621 := rfl
  have hBridge38 : ((q11EdgeS003G009082F02AtanReduced - ((q11EdgeS003G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F02AtanReduced * ((q11EdgeS003G009082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082F02AtanDown_exact : rdn q11EdgeS003G009082F02AtanRatio = q11EdgeS003G009082F02AtanDown := by
  have hBridge1 : q11EdgeS003G009082F02AtanRatio = N3.frac (1180954454150000000000) (24656984520235721939621) := rfl
  have hInt2 : 0 < (24656984520235721939621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52661474202 : Int) * 24656984520235721939621 ≤ (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277240588203306842558 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 < ((52661474202 : Int)+1) * 24656984520235721939621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24379743932032415097062 rfl
  have hBridge5 : (rdn q11EdgeS003G009082F02AtanRatio) = N3.frac (52661474202) 1099511627776 := root129_rdn_cert (52661474202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52661474202 : Int) * 549755813888 = (26330737101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082F02AtanRatio) = q11EdgeS003G009082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082F02AtanUp_exact : rup q11EdgeS003G009082F02AtanRatio = q11EdgeS003G009082F02AtanUp := by
  have hBridge1 : q11EdgeS003G009082F02AtanRatio = N3.frac (1180954454150000000000) (24656984520235721939621) := rfl
  have hInt2 : 0 < (24656984520235721939621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52661474203 : Int)-1) * 24656984520235721939621 < (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277240588203306842557 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 ≤ (52661474203 : Int) * 24656984520235721939621 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24379743932032415097063 rfl
  have hBridge5 : (rup q11EdgeS003G009082F02AtanRatio) = N3.frac (52661474203) 1099511627776 := root129_rup_cert (52661474203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F02AtanUp = N3.frac (52661474203) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52661474203 : Int) * 1099511627776 = (52661474203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082F02AtanRatio) = q11EdgeS003G009082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082F02AtanH0 : Rat := ((970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G009082F02AtanH1 : Rat := ((3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G009082F02AtanH2 : Rat := ((2122260960830128491589552058599152173706737185955321601279753448827605813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G009082F02AtanH3 : Rat := ((1002993014418159367487168902238891010080766497271 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G009082F02AtanH4 : Rat := ((3318306234493692429484175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G009082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F02AtanP1 : Rat := ((693307716281977884201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G009082F02AtanP2 : Rat := ((480675589456131541795327117010472565408401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G009082F02AtanP3 : Rat := ((333256095198324127139585259429181823847253314875133495450572601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G009082F02AtanP4 : Rat := ((231049022298999516235949942253943887686741904294482404459706664446067237203921376801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G009082F02AtanP5 : Rat := ((160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G009082F02AtanP6 : Rat := ((111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G009082F02AtanH6_exact : hsum (-q11EdgeS003G009082F02AtanDown ^ 2) 6 0 = q11EdgeS003G009082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge8 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (-693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082F02AtanH5_exact : hsum (-q11EdgeS003G009082F02AtanDown ^ 2) 5 1 = q11EdgeS003G009082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge8 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (-693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-693307716281977884201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH6)) = q11EdgeS003G009082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F02AtanDown ^ 2) 5 0 q11EdgeS003G009082F02AtanH6 q11EdgeS003G009082F02AtanH5 q11EdgeS003G009082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3fd58185e9f936f7 : q11EdgeS003G009082F02AtanH4 = N3.frac (3318306234493692429484175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanH4_exact : hsum (-q11EdgeS003G009082F02AtanDown ^ 2) 4 2 = q11EdgeS003G009082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge8 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (-693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F02AtanH4 = N3.frac (3318306234493692429484175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3fd58185e9f936f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-693307716281977884201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-693307716281977884201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH5) = N3.frac (-693307716281977884201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-693307716281977884201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318306234493692429484175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH5)) = N3.frac (3318306234493692429484175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318306234493692429484175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318306234493692429484175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH5)) = q11EdgeS003G009082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F02AtanDown ^ 2) 4 1 q11EdgeS003G009082F02AtanH5 q11EdgeS003G009082F02AtanH4 q11EdgeS003G009082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d3621aec21368ce9 : q11EdgeS003G009082F02AtanH3 = N3.frac (1002993014418159367487168902238891010080766497271) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanH3_exact : hsum (-q11EdgeS003G009082F02AtanDown ^ 2) 3 3 = q11EdgeS003G009082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge8 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (-693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F02AtanH3 = N3.frac (1002993014418159367487168902238891010080766497271) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3621aec21368ce9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F02AtanH4 = N3.frac (3318306234493692429484175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3fd58185e9f936f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-693307716281977884201 : Int) * (3318306234493692429484175 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-255623035262341253980631464793366561812446575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH4) = N3.frac (-255623035262341253980631464793366561812446575) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-255623035262341253980631464793366561812446575 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002993014418159367487168902238891010080766497271 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH4)) = N3.frac (1002993014418159367487168902238891010080766497271) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002993014418159367487168902238891010080766497271 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002993014418159367487168902238891010080766497271 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH4)) = q11EdgeS003G009082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F02AtanDown ^ 2) 3 2 q11EdgeS003G009082F02AtanH4 q11EdgeS003G009082F02AtanH3 q11EdgeS003G009082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e27254d63dbe6318 : q11EdgeS003G009082F02AtanH2 = N3.frac (2122260960830128491589552058599152173706737185955321601279753448827605813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanH2_exact : hsum (-q11EdgeS003G009082F02AtanDown ^ 2) 2 4 = q11EdgeS003G009082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge8 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (-693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F02AtanH2 = N3.frac (2122260960830128491589552058599152173706737185955321601279753448827605813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e27254d63dbe6318
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F02AtanH3 = N3.frac (1002993014418159367487168902238891010080766497271) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3621aec21368ce9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-693307716281977884201 : Int) * (1002993014418159367487168902238891010080766497271 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-695382796273030988070549396434333129640875494631491542060802420515471 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH3) = N3.frac (-695382796273030988070549396434333129640875494631491542060802420515471) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-695382796273030988070549396434333129640875494631491542060802420515471 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122260960830128491589552058599152173706737185955321601279753448827605813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH3)) = N3.frac (2122260960830128491589552058599152173706737185955321601279753448827605813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122260960830128491589552058599152173706737185955321601279753448827605813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122260960830128491589552058599152173706737185955321601279753448827605813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH3)) = q11EdgeS003G009082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F02AtanDown ^ 2) 2 3 q11EdgeS003G009082F02AtanH3 q11EdgeS003G009082F02AtanH2 q11EdgeS003G009082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_295639173546566c : q11EdgeS003G009082F02AtanH1 = N3.frac (3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanH1_exact : hsum (-q11EdgeS003G009082F02AtanDown ^ 2) 1 5 = q11EdgeS003G009082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge8 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (-693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F02AtanH1 = N3.frac (3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_295639173546566c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F02AtanH2 = N3.frac (2122260960830128491589552058599152173706737185955321601279753448827605813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e27254d63dbe6318
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-693307716281977884201 : Int) * (2122260960830128491589552058599152173706737185955321601279753448827605813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1471379900107532503947738515843865865890186110121207072583578818695166475358694119150188460413 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH2) = N3.frac (-1471379900107532503947738515843865865890186110121207072583578818695166475358694119150188460413) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1471379900107532503947738515843865865890186110121207072583578818695166475358694119150188460413 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH2)) = N3.frac (3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH2)) = q11EdgeS003G009082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F02AtanDown ^ 2) 1 4 q11EdgeS003G009082F02AtanH2 q11EdgeS003G009082F02AtanH1 q11EdgeS003G009082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd6d2d2eba2b58be : q11EdgeS003G009082F02AtanH0 = N3.frac (970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanH0_exact : hsum (-q11EdgeS003G009082F02AtanDown ^ 2) 0 6 = q11EdgeS003G009082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge8 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (-693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F02AtanH0 = N3.frac (970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd6d2d2eba2b58be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F02AtanH1 = N3.frac (3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_295639173546566c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-693307716281977884201 : Int) * (3207910113540108581090044897246521387254053039745071208585417306557799635048715369825519760675721 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-741356278285451020423523105898338510110643192071235262430287667843819268415691648397651049111140014604563896550061307 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH1) = N3.frac (-741356278285451020423523105898338510110643192071235262430287667843819268415691648397651049111140014604563896550061307) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-741356278285451020423523105898338510110643192071235262430287667843819268415691648397651049111140014604563896550061307 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH1)) = N3.frac (970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F02AtanDown ^ 2)) * q11EdgeS003G009082F02AtanH1)) = q11EdgeS003G009082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F02AtanDown ^ 2) 0 5 q11EdgeS003G009082F02AtanH1 q11EdgeS003G009082F02AtanH0 q11EdgeS003G009082F02AtanH1_exact hBridge33
theorem q11EdgeS003G009082F02AtanP0_exact : (q11EdgeS003G009082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_caf6070293e1bb93 : q11EdgeS003G009082F02AtanP1 = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanP1_exact : (q11EdgeS003G009082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G009082F02AtanP1 = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_caf6070293e1bb93
  have hBridge2 : q11EdgeS003G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge10 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (693307716281977884201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F02AtanP0 * (q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (693307716281977884201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (693307716281977884201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F02AtanP0 * (q11EdgeS003G009082F02AtanDown ^ 2)) = q11EdgeS003G009082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02AtanDown ^ 2) 0 q11EdgeS003G009082F02AtanP0 q11EdgeS003G009082F02AtanP1 q11EdgeS003G009082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a63167a23d86c1e : q11EdgeS003G009082F02AtanP2 = N3.frac (480675589456131541795327117010472565408401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanP2_exact : (q11EdgeS003G009082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G009082F02AtanP2 = N3.frac (480675589456131541795327117010472565408401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a63167a23d86c1e
  have hBridge2 : q11EdgeS003G009082F02AtanP1 = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_caf6070293e1bb93
  have hBridge3 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge10 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (693307716281977884201 : Int) * (693307716281977884201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (480675589456131541795327117010472565408401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F02AtanP1 * (q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (480675589456131541795327117010472565408401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (480675589456131541795327117010472565408401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (480675589456131541795327117010472565408401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F02AtanP1 * (q11EdgeS003G009082F02AtanDown ^ 2)) = q11EdgeS003G009082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02AtanDown ^ 2) 1 q11EdgeS003G009082F02AtanP1 q11EdgeS003G009082F02AtanP2 q11EdgeS003G009082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d72bdab72a1d56c : q11EdgeS003G009082F02AtanP3 = N3.frac (333256095198324127139585259429181823847253314875133495450572601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanP3_exact : (q11EdgeS003G009082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G009082F02AtanP3 = N3.frac (333256095198324127139585259429181823847253314875133495450572601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d72bdab72a1d56c
  have hBridge2 : q11EdgeS003G009082F02AtanP2 = N3.frac (480675589456131541795327117010472565408401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0a63167a23d86c1e
  have hBridge3 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge10 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (480675589456131541795327117010472565408401 : Int) * (693307716281977884201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (333256095198324127139585259429181823847253314875133495450572601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F02AtanP2 * (q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (333256095198324127139585259429181823847253314875133495450572601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333256095198324127139585259429181823847253314875133495450572601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (333256095198324127139585259429181823847253314875133495450572601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F02AtanP2 * (q11EdgeS003G009082F02AtanDown ^ 2)) = q11EdgeS003G009082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02AtanDown ^ 2) 2 q11EdgeS003G009082F02AtanP2 q11EdgeS003G009082F02AtanP3 q11EdgeS003G009082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_64f97a7234d39696 : q11EdgeS003G009082F02AtanP4 = N3.frac (231049022298999516235949942253943887686741904294482404459706664446067237203921376801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanP4_exact : (q11EdgeS003G009082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G009082F02AtanP4 = N3.frac (231049022298999516235949942253943887686741904294482404459706664446067237203921376801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64f97a7234d39696
  have hBridge2 : q11EdgeS003G009082F02AtanP3 = N3.frac (333256095198324127139585259429181823847253314875133495450572601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d72bdab72a1d56c
  have hBridge3 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge10 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333256095198324127139585259429181823847253314875133495450572601 : Int) * (693307716281977884201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (231049022298999516235949942253943887686741904294482404459706664446067237203921376801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F02AtanP3 * (q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (231049022298999516235949942253943887686741904294482404459706664446067237203921376801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231049022298999516235949942253943887686741904294482404459706664446067237203921376801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (231049022298999516235949942253943887686741904294482404459706664446067237203921376801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F02AtanP3 * (q11EdgeS003G009082F02AtanDown ^ 2)) = q11EdgeS003G009082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02AtanDown ^ 2) 3 q11EdgeS003G009082F02AtanP3 q11EdgeS003G009082F02AtanP4 q11EdgeS003G009082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_92b913c9b9c6a748 : q11EdgeS003G009082F02AtanP5 = N3.frac (160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanP5_exact : (q11EdgeS003G009082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G009082F02AtanP5 = N3.frac (160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92b913c9b9c6a748
  have hBridge2 : q11EdgeS003G009082F02AtanP4 = N3.frac (231049022298999516235949942253943887686741904294482404459706664446067237203921376801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64f97a7234d39696
  have hBridge3 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge10 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231049022298999516235949942253943887686741904294482404459706664446067237203921376801 : Int) * (693307716281977884201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F02AtanP4 * (q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F02AtanP4 * (q11EdgeS003G009082F02AtanDown ^ 2)) = q11EdgeS003G009082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02AtanDown ^ 2) 4 q11EdgeS003G009082F02AtanP4 q11EdgeS003G009082F02AtanP5 q11EdgeS003G009082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_608522b21394202b : q11EdgeS003G009082F02AtanP6 = N3.frac (111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanP6_exact : (q11EdgeS003G009082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G009082F02AtanP6 = N3.frac (111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_608522b21394202b
  have hBridge2 : q11EdgeS003G009082F02AtanP5 = N3.frac (160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92b913c9b9c6a748
  have hBridge3 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26330737101 : Int) * (26330737101 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (693307716281977884201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F02AtanDown ^ 2) = (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanDown) := pow_two q11EdgeS003G009082F02AtanDown
  have hBridge10 : (q11EdgeS003G009082F02AtanDown ^ 2) = N3.frac (693307716281977884201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160188069999303138141232923941749440974370779645582045690271225605052493205882067215624037526700865821001 : Int) * (693307716281977884201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F02AtanP5 * (q11EdgeS003G009082F02AtanDown ^ 2)) = N3.frac (111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F02AtanP5 * (q11EdgeS003G009082F02AtanDown ^ 2)) = q11EdgeS003G009082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F02AtanDown ^ 2) 5 q11EdgeS003G009082F02AtanP5 q11EdgeS003G009082F02AtanP6 q11EdgeS003G009082F02AtanP5_exact hBridge19
def q11EdgeS003G009082F02AtanSeries : QI := ⟨((100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Rat) / (5005 * 2 ^ 507)), ((100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G009082F02AtanShifted : QI := ⟨((100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Rat) / (5005 * 2 ^ 507)), ((100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G009082F02AtanPositive : QI := ⟨((60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719 : Rat) / (95462799072265625 * 2 ^ 507)), ((60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G009082F02AtanValue : QI := ⟨((1674487564463 : Rat) / 1099511627776), ((1674487564465 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c0a140d5cfdaae2c : q11EdgeS003G009082F02AtanSeries.lo = N3.frac (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d690930b0481b27 : q11EdgeS003G009082F02AtanSeries.hi = N3.frac (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanSeries_exact : atser q11EdgeS003G009082F02AtanRatio = q11EdgeS003G009082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082F02AtanRatio q11EdgeS003G009082F02AtanDown q11EdgeS003G009082F02AtanUp q11EdgeS003G009082F02AtanH0 q11EdgeS003G009082F02AtanP6 q11EdgeS003G009082F02AtanSeries
    q11EdgeS003G009082F02AtanDown_exact q11EdgeS003G009082F02AtanUp_exact q11EdgeS003G009082F02AtanH0_exact q11EdgeS003G009082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F02AtanDown = N3.frac (26330737101) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G009082F02AtanUp = N3.frac (52661474203) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082F02AtanH0 = N3.frac (970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cd6d2d2eba2b58be
  have hBridge7 : q11EdgeS003G009082F02AtanP6 = N3.frac (111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_608522b21394202b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (26330737101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26330737101 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (26330737101 : Int) * (970124076400874516770132024961640305647054132432197370635815661812770765181275577816849869471253181374870749784609884933 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (25544082011061865187564761998325720497717868056187826673955119405890392102366771847327341441033733395791591440433315256016683999233 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanH0) = N3.frac (25544082011061865187564761998325720497717868056187826673955119405890392102366771847327341441033733395791591440433315256016683999233) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26330737101 : Int) * (111059624986834473348975866359540505776833084109645385899869608745655652890619451876357333773724999649236803331756658771905201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2924281788063989103955674564706771000770363714050093314467158978061589372137411496393086113129261187235371483822125466629201372425562301 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanP6) = N3.frac (2924281788063989103955674564706771000770363714050093314467158978061589372137411496393086113129261187235371483822125466629201372425562301) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2924281788063989103955674564706771000770363714050093314467158978061589372137411496393086113129261187235371483822125466629201372425562301 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2924281788063989103955674564706771000770363714050093314467158978061589372137411496393086113129261187235371483822125466629201372425562301 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanP6) / (13 : Rat)) = N3.frac (2924281788063989103955674564706771000770363714050093314467158978061589372137411496393086113129261187235371483822125466629201372425562301) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((25544082011061865187564761998325720497717868056187826673955119405890392102366771847327341441033733395791591440433315256016683999233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2924281788063989103955674564706771000770363714050093314467158978061589372137411496393086113129261187235371483822125466629201372425562301 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanH0) - ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanP6) / (13 : Rat))) = N3.frac (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((25544082011061865187564761998325720497717868056187826673955119405890392102366771847327341441033733395791591440433315256016683999233 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2924281788063989103955674564706771000770363714050093314467158978061589372137411496393086113129261187235371483822125466629201372425562301 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (100362925914960380174896473420797001897709452651619270941913454416787407472924388119400607580423251979901395551071947580582750824699743832356686489840665661 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanH0) + ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanP6) / (13 : Rat))) = N3.frac (100362925914960380174896473420797001897709452651619270941913454416787407472924388119400607580423251979901395551071947580582750824699743832356686489840665661) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52661474203 : Int) * 549755813888 - (26330737101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G009082F02AtanUp - q11EdgeS003G009082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((100362925914960380174896473420797001897709452651619270941913454416787407472924388119400607580423251979901395551071947580582750824699743832356686489840665661 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanH0) + ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F02AtanUp - q11EdgeS003G009082F02AtanDown)) = N3.frac (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082F02AtanSeries.lo = N3.frac (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0a140d5cfdaae2c
  have hBridge52 : q11EdgeS003G009082F02AtanSeries.hi = N3.frac (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d690930b0481b27
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanH0) - ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanP6) / (13 : Rat))) = q11EdgeS003G009082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanH0) + ((q11EdgeS003G009082F02AtanDown * q11EdgeS003G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F02AtanUp - q11EdgeS003G009082F02AtanDown)) = q11EdgeS003G009082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f08ae797e0949418 : q11EdgeS003G009082F02AtanShifted.lo = N3.frac (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e4f6a250cc42da4 : q11EdgeS003G009082F02AtanShifted.hi = N3.frac (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanShifted_exact : atanS q11EdgeS003G009082F02AtanReduced = q11EdgeS003G009082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082F02AtanReduced q11EdgeS003G009082F02AtanRatio q11EdgeS003G009082F02AtanIndex q11EdgeS003G009082F02AtanSeries q11EdgeS003G009082F02AtanShifted
    q11EdgeS003G009082F02AtanIndex_exact q11EdgeS003G009082F02AtanRatio_exact q11EdgeS003G009082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F02AtanSeries.lo = N3.frac (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0a140d5cfdaae2c
  have hBridge5 : q11EdgeS003G009082F02AtanSeries.hi = N3.frac (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6d690930b0481b27
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082F02AtanSeries.lo) = N3.frac (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082F02AtanSeries.hi) = N3.frac (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082F02AtanShifted.lo = N3.frac (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f08ae797e0949418
  have hBridge17 : q11EdgeS003G009082F02AtanShifted.hi = N3.frac (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e4f6a250cc42da4
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082F02AtanSeries.lo) = q11EdgeS003G009082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082F02AtanSeries.hi) = q11EdgeS003G009082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a0cf55a342ff20e1 : q11EdgeS003G009082F02AtanPositive.lo = N3.frac (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1a82a52cf8486b0 : q11EdgeS003G009082F02AtanPositive.hi = N3.frac (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F02AtanPositive_exact : atanP q11EdgeS003G009082F02AtanMagnitude = q11EdgeS003G009082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082F02AtanMagnitude q11EdgeS003G009082F02AtanReduced q11EdgeS003G009082F02AtanShifted q11EdgeS003G009082F02AtanPositive
    q11EdgeS003G009082F02AtanReduced_exact q11EdgeS003G009082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F02AtanMagnitude = N3.frac (24656984520235721939621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (24656984520235721939621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23476030066085721939620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082F02AtanShifted.lo = N3.frac (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f08ae797e0949418
  have hBridge24 : q11EdgeS003G009082F02AtanShifted.hi = N3.frac (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e4f6a250cc42da4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (100362925916867649644419366623685782920062333188761816560082177635787661450332223269888025418399586458152467000736856490526920764591310863396095409269130301 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F02AtanShifted.hi) = N3.frac (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (100362925914960377923199496611525391851840037827405600348733394598215555333211975011976791034616399757225088441540833409346708281663134527871629722157693891 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F02AtanShifted.lo) = N3.frac (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082F02AtanPositive.lo = N3.frac (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0cf55a342ff20e1
  have hBridge46 : q11EdgeS003G009082F02AtanPositive.hi = N3.frac (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1a82a52cf8486b0
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F02AtanShifted.hi) = q11EdgeS003G009082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F02AtanShifted.lo) = q11EdgeS003G009082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082F02AtanValue_exact : atanI q11EdgeS003G009082F02AtanArgument = q11EdgeS003G009082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082F02AtanArgument q11EdgeS003G009082F02AtanMagnitude q11EdgeS003G009082F02AtanPositive q11EdgeS003G009082F02AtanValue
    q11EdgeS003G009082F02AtanMagnitude_exact q11EdgeS003G009082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F02AtanArgument = N3.frac (24656984520235721939621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (24656984520235721939621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24656984520235721939621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F02AtanPositive.lo = N3.frac (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a0cf55a342ff20e1
  have hBridge10 : q11EdgeS003G009082F02AtanPositive.hi = N3.frac (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1a82a52cf8486b0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1674487564463 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31178149598203406188653861029899772654131926225184664225789747462392536654185845449457522216870658920457959918910866073135991876561448287100028647225011749133473697234944 rfl
  have hInt13 : (60914974380445749968561862403137499445998113426916354804686698446101847763704571418571521725739923120667296800127284267066004242170408639591064388379425379000050644889719 : Int) * 1099511627776 < ((1674487564463 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8820190227285339073592267955994108588163712057153078135938458829895426360964047488019935820461251007618670584161492704698803946222136654872406119827788250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G009082F02AtanPositive.lo) = N3.frac (1674487564463) 1099511627776 := root129_rdn_cert (1674487564463 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1674487564465 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31178197039604787933133306929351369424600590879046703846356074921137655909417881866770558403361117403799623688303712431771019482400997511305748315819783023354471207927807 rfl
  have hInt17 : (60914974380482128289860560729388974068843735386568957607263319136246524949731967185176837318704603606109066768521265423937150114468183464782203426527908970099378150756233 : Int) * 1099511627776 ≤ (1674487564465 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8820142785883957329112822056542511817695047403291038515372131371150307105732011070706899633970792524277006814768646346063776340382587430666686451233016976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G009082F02AtanPositive.hi) = N3.frac (1674487564465) 1099511627776 := root129_rup_cert (1674487564465 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082F02AtanValue.lo = N3.frac (1674487564463) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G009082F02AtanValue.hi = N3.frac (1674487564465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674487564463 : Int) * 1099511627776 = (1674487564463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082F02AtanPositive.lo) = q11EdgeS003G009082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674487564465 : Int) * 1099511627776 = (1674487564465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082F02AtanPositive.hi) = q11EdgeS003G009082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082F02 : EV := ⟨⟨((1768128744379 : Rat) / 549755813888), ((3536257488911 : Rat) / 1099511627776)⟩, ⟨((872015119353 : Rat) / 549755813888), ((1744030238737 : Rat) / 1099511627776)⟩, ⟨((1674487564463 : Rat) / 1099511627776), ((1674487564465 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G009082F02AtU_exact : edge q11EdgeS003G009082F02U q11EdgeS003G009082Y = q11EdgeS003G009082F02 := by
  refine q11Edge082_exact q11EdgeS003G009082F02U q11EdgeS003G009082Y q11EdgeS003G009082F02LogArgument q11EdgeS003G009082F02AtanArgument q11EdgeS003G009082F02LogValue q11EdgeS003G009082F02AtanValue q11EdgeS003G009082F02
    q11EdgeS003G009082F02LogArgument_exact q11EdgeS003G009082F02AtanArgument_exact q11EdgeS003G009082F02LogValue_exact q11EdgeS003G009082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F02U = N3.frac (24656984520235721939621) (5053189428987880645000) := rfl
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
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (24656984520235721939621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24656984520235721939621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082F02LogValue.lo = N3.frac (872015119353) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G009082F02LogValue.hi = N3.frac (1744030238737) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (872015119353 : Int) * (549755813888 : Int) = (872015119353 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.lo) = N3.frac (872015119353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1744030238737 : Int) * (1099511627776 : Int) = (1744030238737 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.hi) = N3.frac (1744030238737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082F02AtanValue.lo = N3.frac (1674487564463) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G009082F02AtanValue.hi = N3.frac (1674487564465) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((872015119353 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (322259305465 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.lo) - (1 : Rat)) = N3.frac (322259305465) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (555604053452694060816035479552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24656984520235721939621 : Int) * (322259305465 : Int) * (555604053452694060816035479552000 : Int) = (1589188541270483998069025225065753 : Int) * 5053189428987880645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.lo) - (1 : Rat))) = N3.frac (1589188541270483998069025225065753) (555604053452694060816035479552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (1674487564463 : Int) * (8681313335198344700250554368 : Int) = (3089833668236507973236640625 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082F02AtanValue.lo) = N3.frac (3089833668236507973236640625) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (555604053452694060816035479552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (555604053452694060816035479552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1589188541270483998069025225065753 : Int) * 8681313335198344700250554368 + (3089833668236507973236640625 : Int) * 555604053452694060816035479552000) * (555604053452694060816035479552000 : Int) = (1786937896037620508356170225065753 : Int) * 555604053452694060816035479552000 * 8681313335198344700250554368 := rfl
  have hBridge57 : ((q11EdgeS003G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F02AtanValue.lo)) = N3.frac (1786937896037620508356170225065753) (555604053452694060816035479552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1744030238737 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (644518610961 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.hi) - (1 : Rat)) = N3.frac (644518610961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24656984520235721939621 : Int) * (644518610961 : Int) * (5556040534526940608160354795520000 : Int) = (15891885413469206500817559630785781 : Int) * 5053189428987880645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.hi) - (1 : Rat))) = N3.frac (15891885413469206500817559630785781) (5556040534526940608160354795520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (1674487564465 : Int) * (8681313335198344700250554368 : Int) = (3089833668240198455905859375 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082F02AtanValue.hi) = N3.frac (3089833668240198455905859375) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5556040534526940608160354795520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15891885413469206500817559630785781 : Int) * 8681313335198344700250554368 + (3089833668240198455905859375 : Int) * 5556040534526940608160354795520000) * (5556040534526940608160354795520000 : Int) = (17869378961142933512597309630785781 : Int) * 5556040534526940608160354795520000 * 8681313335198344700250554368 := rfl
  have hBridge77 : ((q11EdgeS003G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F02AtanValue.hi)) = N3.frac (17869378961142933512597309630785781) (5556040534526940608160354795520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (555604053452694060816035479552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3536257488758 : Int) * 555604053452694060816035479552000 ≤ (1786937896037620508356170225065753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555286825478380997404578784739328 rfl
  have hInt80 : (1786937896037620508356170225065753 : Int) * 1099511627776 < ((3536257488758 : Int)+1) * 555604053452694060816035479552000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317227974313063411456694812671 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F02AtanValue.lo))) = N3.frac (3536257488758) 1099511627776 := root129_rdn_cert (3536257488758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5556040534526940608160354795520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3536257488911 : Int)-1) * 5556040534526940608160354795520000 < (17869378961142933512597309630785781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4061530077764809923323911582253055 rfl
  have hInt84 : (17869378961142933512597309630785781 : Int) * 1099511627776 ≤ (3536257488911 : Int) * 5556040534526940608160354795520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1494510456762130684836443213266944 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F02AtanValue.hi))) = N3.frac (3536257488911) 1099511627776 := root129_rup_cert (3536257488911 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082F02.g.lo = N3.frac (1768128744379) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3536257488758 : Int) * 549755813888 = (1768128744379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F02AtanValue.lo))) = q11EdgeS003G009082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082F02.g.hi = N3.frac (3536257488911) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3536257488911 : Int) * 1099511627776 = (3536257488911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F02AtanValue.hi))) = q11EdgeS003G009082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082F02.l.lo = N3.frac (872015119353) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872015119353 : Int) * 549755813888 = (872015119353 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.lo) = q11EdgeS003G009082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082F02.l.hi = N3.frac (1744030238737) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1744030238737 : Int) * 1099511627776 = (1744030238737 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F02LogValue.hi) = q11EdgeS003G009082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082F02.a.lo = N3.frac (1674487564463) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674487564463 : Int) * 1099511627776 = (1674487564463 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G009082F02AtanValue.lo = q11EdgeS003G009082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082F02.a.hi = N3.frac (1674487564465) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674487564465 : Int) * 1099511627776 = (1674487564465 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G009082F02AtanValue.hi = q11EdgeS003G009082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082F02_exact : edge (q11EdgeS003G009082X + frequencyEdge 2) q11EdgeS003G009082Y = q11EdgeS003G009082F02 := by
  rw [q11EdgeS003G009082F02U_exact]
  exact q11EdgeS003G009082F02AtU_exact

end Li2Lean.P0.Q11Data
end
