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
def q11EdgeS003G009082P00U : Rat := ((10760713590519050165871 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082P00LogArgument : Rat := ((117187610399958112900051560848470712613188641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082P00AtanArgument : Rat := ((10760713590519050165871 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082P00U_exact : q11EdgeS003G009082X - pinnedEdge 0 = q11EdgeS003G009082P00U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (8 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (10760713590519050165871 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 0) = N3.frac (10760713590519050165871) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P00U = N3.frac (10760713590519050165871) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10760713590519050165871 : Int) * 5053189428987880645000 = (10760713590519050165871 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 0) = q11EdgeS003G009082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P00LogArgument_exact : q11EdgeS003G009082P00U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P00LogArgument := by
  have hBridge1 : q11EdgeS003G009082P00U = N3.frac (10760713590519050165871) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10760713590519050165871 : Int) * (10760713590519050165871 : Int) * (25534723405234863247855550288765616025000000 : Int) = (115792956977181388447829060848470712613188641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082P00U * q11EdgeS003G009082P00U) = N3.frac (115792956977181388447829060848470712613188641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00U ^ 2) = (q11EdgeS003G009082P00U * q11EdgeS003G009082P00U) := pow_two q11EdgeS003G009082P00U
  have hBridge8 : (q11EdgeS003G009082P00U ^ 2) = N3.frac (115792956977181388447829060848470712613188641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115792956977181388447829060848470712613188641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (117187610399958112900051560848470712613188641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P00U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (117187610399958112900051560848470712613188641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P00LogArgument = N3.frac (117187610399958112900051560848470712613188641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117187610399958112900051560848470712613188641 : Int) * 25534723405234863247855550288765616025000000 = (117187610399958112900051560848470712613188641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082P00U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P00AtanArgument_exact : q11EdgeS003G009082P00U / q11EdgeS003G009082Y = q11EdgeS003G009082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P00U = N3.frac (10760713590519050165871) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10760713590519050165871 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (10760713590519050165871 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P00U / q11EdgeS003G009082Y) = N3.frac (10760713590519050165871) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P00AtanArgument = N3.frac (10760713590519050165871) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10760713590519050165871 : Int) * 1180954454150000000000 = (10760713590519050165871 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P00U / q11EdgeS003G009082Y) = q11EdgeS003G009082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P00LogK : Int := 2
def q11EdgeS003G009082P00LogDown : Rat := ((1261509065725 : Rat) / 1099511627776)
def q11EdgeS003G009082P00LogUp : Rat := ((630754532863 : Rat) / 549755813888)
def q11EdgeS003G009082P00LogY : Rat := ((161997437949 : Rat) / 2361020693501)
theorem q11EdgeS003G009082P00LogK_exact : logRed q11EdgeS003G009082P00LogArgument = q11EdgeS003G009082P00LogK := by
  have hBridge1 : q11EdgeS003G009082P00LogArgument = N3.frac (117187610399958112900051560848470712613188641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12472611125514853591655186716637034945923039 : Int) * 117187610399958112900051560848470712613188641 + (57241093629679514104077920277003126466344351 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P00LogArgument.num = (117187610399958112900051560848470712613188641 : Int) ∧ q11EdgeS003G009082P00LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-12472611125514853591655186716637034945923039) (57241093629679514104077920277003126466344351) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117187610399958112900051560848470712613188641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117187610399958112900051560848470712613188641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117187610399958112900051560848470712613188641 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102138893620939452991422201155062464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117187610399958112900051560848470712613188641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (117187610399958112900051560848470712613188641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P00LogArgument / pow2z (2 : Int)) = N3.frac (117187610399958112900051560848470712613188641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102138893620939452991422201155062464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102138893620939452991422201155062464099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (117187610399958112900051560848470712613188641 : Int) * 3 ≤ (4 : Int) * 102138893620939452991422201155062464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56992743283883473265534122074837718560434077 rfl
  have hBridge42 : (q11EdgeS003G009082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102138893620939452991422201155062464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102138893620939452991422201155062464099999999 rfl
  have hInt45 : (2 : Int) * 102138893620939452991422201155062464100000000 ≤ (117187610399958112900051560848470712613188641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147285043957995432717310280235287209639565923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117187610399958112900051560848470712613188641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G009082P00LogDown_exact : rdn (q11EdgeS003G009082P00LogArgument / pow2z q11EdgeS003G009082P00LogK) = q11EdgeS003G009082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogArgument = N3.frac (117187610399958112900051560848470712613188641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102138893620939452991422201155062464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117187610399958112900051560848470712613188641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (117187610399958112900051560848470712613188641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P00LogArgument / pow2z q11EdgeS003G009082P00LogK) = N3.frac (117187610399958112900051560848470712613188641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102138893620939452991422201155062464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1261509065725 : Int) * 102138893620939452991422201155062464100000000 ≤ (117187610399958112900051560848470712613188641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101159476951298244685679964782384339163292416 rfl
  have hInt18 : (117187610399958112900051560848470712613188641 : Int) * 1099511627776 < ((1261509065725 : Int)+1) * 102138893620939452991422201155062464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 979416669641208305742236372678124936707583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P00LogArgument / pow2z q11EdgeS003G009082P00LogK)) = N3.frac (1261509065725) 1099511627776 := root129_rdn_cert (1261509065725 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P00LogDown = N3.frac (1261509065725) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1261509065725 : Int) * 1099511627776 = (1261509065725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P00LogArgument / pow2z q11EdgeS003G009082P00LogK)) = q11EdgeS003G009082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P00LogUp_exact : rup (q11EdgeS003G009082P00LogArgument / pow2z q11EdgeS003G009082P00LogK) = q11EdgeS003G009082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogArgument = N3.frac (117187610399958112900051560848470712613188641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102138893620939452991422201155062464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117187610399958112900051560848470712613188641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (117187610399958112900051560848470712613188641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P00LogArgument / pow2z q11EdgeS003G009082P00LogK) = N3.frac (117187610399958112900051560848470712613188641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102138893620939452991422201155062464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1261509065726 : Int)-1) * 102138893620939452991422201155062464100000000 < (117187610399958112900051560848470712613188641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101159476951298244685679964782384339163292415 rfl
  have hInt18 : (117187610399958112900051560848470712613188641 : Int) * 1099511627776 ≤ (1261509065726 : Int) * 102138893620939452991422201155062464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 979416669641208305742236372678124936707584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P00LogArgument / pow2z q11EdgeS003G009082P00LogK)) = N3.frac (1261509065726) 1099511627776 := root129_rup_cert (1261509065726 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P00LogUp = N3.frac (630754532863) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1261509065726 : Int) * 549755813888 = (630754532863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P00LogArgument / pow2z q11EdgeS003G009082P00LogK)) = q11EdgeS003G009082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P00LogY_exact : logCoordinate q11EdgeS003G009082P00LogDown = q11EdgeS003G009082P00LogY := by
  have hBridge1 : q11EdgeS003G009082P00LogDown = N3.frac (1261509065725) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1261509065725 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (161997437949 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P00LogDown - (1 : Rat)) = N3.frac (161997437949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1261509065725 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2361020693501 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P00LogDown + (1 : Rat)) = N3.frac (2361020693501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161997437949 : Int) * 1099511627776 * (2361020693501 : Int) = (161997437949 : Int) * 1099511627776 * (2361020693501 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P00LogDown - (1 : Rat)) / (q11EdgeS003G009082P00LogDown + (1 : Rat))) = N3.frac (161997437949) (2361020693501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P00LogDown = ((q11EdgeS003G009082P00LogDown - (1 : Rat)) / (q11EdgeS003G009082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P00LogDown = N3.frac (161997437949) (2361020693501) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt23 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161997437949 : Int) * 2361020693501 = (161997437949 : Int) * 2361020693501 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P00LogDown = q11EdgeS003G009082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P00LogH0 : Rat := ((2075590054261828381683904335228116685458716389696864856963575342483247598715855527493569806784827718156049616237107635994700012 : Rat) / 2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385)
def q11EdgeS003G009082P00LogH1 : Rat := ((372810569393156096444222573771272632010623493045862947075650401384569377724371278249109317773610249281 : Rat) / 1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155)
def q11EdgeS003G009082P00LogH2 : Rat := ((13382978809090394862095963613058784897668296570429134608299648799344305198432 : Rat) / 66689811625278357023752334039226729699043884249703639453804150596224295735385)
def q11EdgeS003G009082P00LogH3 : Rat := ((343072000850201730117869704924211146432930452461671 : Rat) / 2392709088901088865527439690672082506581797693098077)
def q11EdgeS003G009082P00LogH4 : Rat := ((61554794395657733767946420 : Rat) / 551867452798854355380063099)
def q11EdgeS003G009082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P00LogP1 : Rat := ((26243169902040105326601 : Rat) / 5574418715139942983637001)
def q11EdgeS003G009082P00LogP2 : Rat := ((688703966507343671403932094763425772878213201 : Rat) / 31074144011702452799057658320416655929633736274001)
def q11EdgeS003G009082P00LogP3 : Rat := ((18073775205261158196866030016953952174064725860473177890223414659801 : Rat) / 173220289935787940321434633868121375841672426622606855724166624925257911001)
def q11EdgeS003G009082P00LogP4 : Rat := ((474313153482948353499175244230139347802835086520569353319350783211442954679290770410666401 : Rat) / 965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001)
def q11EdgeS003G009082P00LogP5 : Rat := ((12447480673625439184701596035605391717879255252197545389832639794774010576843493676085486072044227384906162233001 : Rat) / 5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001)
def q11EdgeS003G009082P00LogP6 : Rat := ((326661350170313021111267727658206456951302867764248130515706816660250531145748232711944901986452558242528736162409324109993996565359601 : Rat) / 30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001)
theorem q11EdgeS003G009082P00LogH6_exact : hsum (q11EdgeS003G009082P00LogY ^ 2) 6 0 = q11EdgeS003G009082P00LogH6 := by
  have hBridge1 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt2 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge6 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge8 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P00LogH5_exact : hsum (q11EdgeS003G009082P00LogY ^ 2) 5 1 = q11EdgeS003G009082P00LogH5 := by
  have hBridge1 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt2 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge6 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge8 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26243169902040105326601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5574418715139942983637001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH6)) = q11EdgeS003G009082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 5 0 q11EdgeS003G009082P00LogH6 q11EdgeS003G009082P00LogH5 q11EdgeS003G009082P00LogH6_exact hBridge32
theorem q11EdgeS003G009082P00LogH4_exact : hsum (q11EdgeS003G009082P00LogY ^ 2) 4 2 = q11EdgeS003G009082P00LogH4 := by
  have hBridge1 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt2 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge6 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge8 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogH4 = N3.frac (61554794395657733767946420) (551867452798854355380063099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61318605866539372820007011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26243169902040105326601 : Int) * (1 : Int) * (61318605866539372820007011 : Int) = (26243169902040105326601 : Int) * 5574418715139942983637001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH5) = N3.frac (26243169902040105326601) (61318605866539372820007011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61318605866539372820007011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (551867452798854355380063099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61318605866539372820007011 + (26243169902040105326601 : Int) * 9) * (551867452798854355380063099 : Int) = (61554794395657733767946420 : Int) * 9 * 61318605866539372820007011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH5)) = N3.frac (61554794395657733767946420) (551867452798854355380063099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (551867452798854355380063099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (551867452798854355380063099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61554794395657733767946420 : Int) * 551867452798854355380063099 = (61554794395657733767946420 : Int) * 551867452798854355380063099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH5)) = q11EdgeS003G009082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 4 1 q11EdgeS003G009082P00LogH5 q11EdgeS003G009082P00LogH4 q11EdgeS003G009082P00LogH5_exact hBridge32
theorem q11EdgeS003G009082P00LogH3_exact : hsum (q11EdgeS003G009082P00LogY ^ 2) 3 3 = q11EdgeS003G009082P00LogH3 := by
  have hBridge1 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt2 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge6 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge8 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogH3 = N3.frac (343072000850201730117869704924211146432930452461671) (2392709088901088865527439690672082506581797693098077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P00LogH4 = N3.frac (61554794395657733767946420) (551867452798854355380063099) := rfl
  have hInt19 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (551867452798854355380063099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341815584128726980789634241524583215225971099014011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26243169902040105326601 : Int) * (61554794395657733767946420 : Int) * (341815584128726980789634241524583215225971099014011 : Int) = (179488103067821332605066199946847315279907635380 : Int) * 5574418715139942983637001 * 551867452798854355380063099 := rfl
  have hBridge23 : ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH4) = N3.frac (179488103067821332605066199946847315279907635380) (341815584128726980789634241524583215225971099014011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341815584128726980789634241524583215225971099014011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2392709088901088865527439690672082506581797693098077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 341815584128726980789634241524583215225971099014011 + (179488103067821332605066199946847315279907635380 : Int) * 7) * (2392709088901088865527439690672082506581797693098077 : Int) = (343072000850201730117869704924211146432930452461671 : Int) * 7 * 341815584128726980789634241524583215225971099014011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH4)) = N3.frac (343072000850201730117869704924211146432930452461671) (2392709088901088865527439690672082506581797693098077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2392709088901088865527439690672082506581797693098077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2392709088901088865527439690672082506581797693098077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343072000850201730117869704924211146432930452461671 : Int) * 2392709088901088865527439690672082506581797693098077 = (343072000850201730117869704924211146432930452461671 : Int) * 2392709088901088865527439690672082506581797693098077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH4)) = q11EdgeS003G009082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 3 2 q11EdgeS003G009082P00LogH4 q11EdgeS003G009082P00LogH3 q11EdgeS003G009082P00LogH4_exact hBridge32
theorem q11EdgeS003G009082P00LogH2_exact : hsum (q11EdgeS003G009082P00LogY ^ 2) 2 4 = q11EdgeS003G009082P00LogH2 := by
  have hBridge1 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt2 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge6 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge8 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogH2 = N3.frac (13382978809090394862095963613058784897668296570429134608299648799344305198432) (66689811625278357023752334039226729699043884249703639453804150596224295735385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P00LogH3 = N3.frac (343072000850201730117869704924211146432930452461671) (2392709088901088865527439690672082506581797693098077) := rfl
  have hInt19 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2392709088901088865527439690672082506581797693098077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13337962325055671404750466807845345939808776849940727890760830119244859147077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26243169902040105326601 : Int) * (343072000850201730117869704924211146432930452461671 : Int) * (13337962325055671404750466807845345939808776849940727890760830119244859147077 : Int) = (9003296806944691469099361042687791571903944097681343507763736019889210271 : Int) * 5574418715139942983637001 * 2392709088901088865527439690672082506581797693098077 := rfl
  have hBridge23 : ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH3) = N3.frac (9003296806944691469099361042687791571903944097681343507763736019889210271) (13337962325055671404750466807845345939808776849940727890760830119244859147077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13337962325055671404750466807845345939808776849940727890760830119244859147077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66689811625278357023752334039226729699043884249703639453804150596224295735385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13337962325055671404750466807845345939808776849940727890760830119244859147077 + (9003296806944691469099361042687791571903944097681343507763736019889210271 : Int) * 5) * (66689811625278357023752334039226729699043884249703639453804150596224295735385 : Int) = (13382978809090394862095963613058784897668296570429134608299648799344305198432 : Int) * 5 * 13337962325055671404750466807845345939808776849940727890760830119244859147077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH3)) = N3.frac (13382978809090394862095963613058784897668296570429134608299648799344305198432) (66689811625278357023752334039226729699043884249703639453804150596224295735385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66689811625278357023752334039226729699043884249703639453804150596224295735385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66689811625278357023752334039226729699043884249703639453804150596224295735385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13382978809090394862095963613058784897668296570429134608299648799344305198432 : Int) * 66689811625278357023752334039226729699043884249703639453804150596224295735385 = (13382978809090394862095963613058784897668296570429134608299648799344305198432 : Int) * 66689811625278357023752334039226729699043884249703639453804150596224295735385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH3)) = q11EdgeS003G009082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 2 3 q11EdgeS003G009082P00LogH3 q11EdgeS003G009082P00LogH2 q11EdgeS003G009082P00LogH3_exact hBridge32
theorem q11EdgeS003G009082P00LogH1_exact : hsum (q11EdgeS003G009082P00LogY ^ 2) 1 5 = q11EdgeS003G009082P00LogH1 := by
  have hBridge1 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt2 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge6 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge8 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogH1 = N3.frac (372810569393156096444222573771272632010623493045862947075650401384569377724371278249109317773610249281) (1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P00LogH2 = N3.frac (13382978809090394862095963613058784897668296570429134608299648799344305198432) (66689811625278357023752334039226729699043884249703639453804150596224295735385) := rfl
  have hInt19 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66689811625278357023752334039226729699043884249703639453804150596224295735385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (371756934033109011694687718575553868343745634070582060429729132510338434052954385946504428161190980385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26243169902040105326601 : Int) * (13382978809090394862095963613058784897668296570429134608299648799344305198432 : Int) * (371756934033109011694687718575553868343745634070582060429729132510338434052954385946504428161190980385 : Int) = (351211786682361583178285065239587888959286325093628881973756291410314557138964100868296537473089632 : Int) * 5574418715139942983637001 * 66689811625278357023752334039226729699043884249703639453804150596224295735385 := rfl
  have hBridge23 : ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH2) = N3.frac (351211786682361583178285065239587888959286325093628881973756291410314557138964100868296537473089632) (371756934033109011694687718575553868343745634070582060429729132510338434052954385946504428161190980385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (371756934033109011694687718575553868343745634070582060429729132510338434052954385946504428161190980385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 371756934033109011694687718575553868343745634070582060429729132510338434052954385946504428161190980385 + (351211786682361583178285065239587888959286325093628881973756291410314557138964100868296537473089632 : Int) * 3) * (1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155 : Int) = (372810569393156096444222573771272632010623493045862947075650401384569377724371278249109317773610249281 : Int) * 3 * 371756934033109011694687718575553868343745634070582060429729132510338434052954385946504428161190980385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH2)) = N3.frac (372810569393156096444222573771272632010623493045862947075650401384569377724371278249109317773610249281) (1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (372810569393156096444222573771272632010623493045862947075650401384569377724371278249109317773610249281 : Int) * 1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155 = (372810569393156096444222573771272632010623493045862947075650401384569377724371278249109317773610249281 : Int) * 1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH2)) = q11EdgeS003G009082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 1 4 q11EdgeS003G009082P00LogH2 q11EdgeS003G009082P00LogH1 q11EdgeS003G009082P00LogH2_exact hBridge32
theorem q11EdgeS003G009082P00LogH0_exact : hsum (q11EdgeS003G009082P00LogY ^ 2) 0 6 = q11EdgeS003G009082P00LogH0 := by
  have hBridge1 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt2 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge6 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge8 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P00LogH0 = N3.frac (2075590054261828381683904335228116685458716389696864856963575342483247598715855527493569806784827718156049616237107635994700012) (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P00LogH1 = N3.frac (372810569393156096444222573771272632010623493045862947075650401384569377724371278249109317773610249281) (1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155) := rfl
  have hInt19 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26243169902040105326601 : Int) * (372810569393156096444222573771272632010623493045862947075650401384569377724371278249109317773610249281 : Int) * (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 : Int) = (3261243704620302721546216123135102123239383300711165246934325105484701185976371492905224050258575506812173091229431843474627 : Int) * 5574418715139942983637001 * 1115270802099327035084063155726661605031236902211746181289187397531015302158863157839513284483572941155 := rfl
  have hBridge23 : ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH1) = N3.frac (3261243704620302721546216123135102123239383300711165246934325105484701185976371492905224050258575506812173091229431843474627) (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 + (3261243704620302721546216123135102123239383300711165246934325105484701185976371492905224050258575506812173091229431843474627 : Int) * 1) * (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 : Int) = (2075590054261828381683904335228116685458716389696864856963575342483247598715855527493569806784827718156049616237107635994700012 : Int) * 1 * 2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH1)) = N3.frac (2075590054261828381683904335228116685458716389696864856963575342483247598715855527493569806784827718156049616237107635994700012) (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2075590054261828381683904335228116685458716389696864856963575342483247598715855527493569806784827718156049616237107635994700012 : Int) * 2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 = (2075590054261828381683904335228116685458716389696864856963575342483247598715855527493569806784827718156049616237107635994700012 : Int) * 2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P00LogY ^ 2) * q11EdgeS003G009082P00LogH1)) = q11EdgeS003G009082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 0 5 q11EdgeS003G009082P00LogH1 q11EdgeS003G009082P00LogH0 q11EdgeS003G009082P00LogH1_exact hBridge32
theorem q11EdgeS003G009082P00LogP0_exact : (q11EdgeS003G009082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P00LogP0 := by
  have hBridge1 : q11EdgeS003G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P00LogP1_exact : (q11EdgeS003G009082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P00LogP1 := by
  have hBridge1 : q11EdgeS003G009082P00LogP1 = N3.frac (26243169902040105326601) (5574418715139942983637001) := rfl
  have hBridge2 : q11EdgeS003G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt4 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge8 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge10 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26243169902040105326601 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 1 * 5574418715139942983637001 := rfl
  have hBridge15 : (q11EdgeS003G009082P00LogP0 * (q11EdgeS003G009082P00LogY ^ 2)) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26243169902040105326601 : Int) * 5574418715139942983637001 = (26243169902040105326601 : Int) * 5574418715139942983637001 := rfl
  have hBridge19 : (q11EdgeS003G009082P00LogP0 * (q11EdgeS003G009082P00LogY ^ 2)) = q11EdgeS003G009082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 0 q11EdgeS003G009082P00LogP0 q11EdgeS003G009082P00LogP1 q11EdgeS003G009082P00LogP0_exact hBridge19
theorem q11EdgeS003G009082P00LogP2_exact : (q11EdgeS003G009082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P00LogP2 := by
  have hBridge1 : q11EdgeS003G009082P00LogP2 = N3.frac (688703966507343671403932094763425772878213201) (31074144011702452799057658320416655929633736274001) := rfl
  have hBridge2 : q11EdgeS003G009082P00LogP1 = N3.frac (26243169902040105326601) (5574418715139942983637001) := rfl
  have hBridge3 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt4 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge8 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge10 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge9.trans hBridge8
  have hInt11 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31074144011702452799057658320416655929633736274001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26243169902040105326601 : Int) * (26243169902040105326601 : Int) * (31074144011702452799057658320416655929633736274001 : Int) = (688703966507343671403932094763425772878213201 : Int) * 5574418715139942983637001 * 5574418715139942983637001 := rfl
  have hBridge15 : (q11EdgeS003G009082P00LogP1 * (q11EdgeS003G009082P00LogY ^ 2)) = N3.frac (688703966507343671403932094763425772878213201) (31074144011702452799057658320416655929633736274001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31074144011702452799057658320416655929633736274001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31074144011702452799057658320416655929633736274001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (688703966507343671403932094763425772878213201 : Int) * 31074144011702452799057658320416655929633736274001 = (688703966507343671403932094763425772878213201 : Int) * 31074144011702452799057658320416655929633736274001 := rfl
  have hBridge19 : (q11EdgeS003G009082P00LogP1 * (q11EdgeS003G009082P00LogY ^ 2)) = q11EdgeS003G009082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 1 q11EdgeS003G009082P00LogP1 q11EdgeS003G009082P00LogP2 q11EdgeS003G009082P00LogP1_exact hBridge19
theorem q11EdgeS003G009082P00LogP3_exact : (q11EdgeS003G009082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P00LogP3 := by
  have hBridge1 : q11EdgeS003G009082P00LogP3 = N3.frac (18073775205261158196866030016953952174064725860473177890223414659801) (173220289935787940321434633868121375841672426622606855724166624925257911001) := rfl
  have hBridge2 : q11EdgeS003G009082P00LogP2 = N3.frac (688703966507343671403932094763425772878213201) (31074144011702452799057658320416655929633736274001) := rfl
  have hBridge3 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt4 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge8 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge10 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge9.trans hBridge8
  have hInt11 : (31074144011702452799057658320416655929633736274001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173220289935787940321434633868121375841672426622606855724166624925257911001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (688703966507343671403932094763425772878213201 : Int) * (26243169902040105326601 : Int) * (173220289935787940321434633868121375841672426622606855724166624925257911001 : Int) = (18073775205261158196866030016953952174064725860473177890223414659801 : Int) * 31074144011702452799057658320416655929633736274001 * 5574418715139942983637001 := rfl
  have hBridge15 : (q11EdgeS003G009082P00LogP2 * (q11EdgeS003G009082P00LogY ^ 2)) = N3.frac (18073775205261158196866030016953952174064725860473177890223414659801) (173220289935787940321434633868121375841672426622606855724166624925257911001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173220289935787940321434633868121375841672426622606855724166624925257911001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173220289935787940321434633868121375841672426622606855724166624925257911001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18073775205261158196866030016953952174064725860473177890223414659801 : Int) * 173220289935787940321434633868121375841672426622606855724166624925257911001 = (18073775205261158196866030016953952174064725860473177890223414659801 : Int) * 173220289935787940321434633868121375841672426622606855724166624925257911001 := rfl
  have hBridge19 : (q11EdgeS003G009082P00LogP2 * (q11EdgeS003G009082P00LogY ^ 2)) = q11EdgeS003G009082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 2 q11EdgeS003G009082P00LogP2 q11EdgeS003G009082P00LogP3 q11EdgeS003G009082P00LogP2_exact hBridge19
theorem q11EdgeS003G009082P00LogP4_exact : (q11EdgeS003G009082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P00LogP4 := by
  have hBridge1 : q11EdgeS003G009082P00LogP4 = N3.frac (474313153482948353499175244230139347802835086520569353319350783211442954679290770410666401) (965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001) := rfl
  have hBridge2 : q11EdgeS003G009082P00LogP3 = N3.frac (18073775205261158196866030016953952174064725860473177890223414659801) (173220289935787940321434633868121375841672426622606855724166624925257911001) := rfl
  have hBridge3 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt4 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge8 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge10 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge9.trans hBridge8
  have hInt11 : (173220289935787940321434633868121375841672426622606855724166624925257911001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18073775205261158196866030016953952174064725860473177890223414659801 : Int) * (26243169902040105326601 : Int) * (965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001 : Int) = (474313153482948353499175244230139347802835086520569353319350783211442954679290770410666401 : Int) * 173220289935787940321434633868121375841672426622606855724166624925257911001 * 5574418715139942983637001 := rfl
  have hBridge15 : (q11EdgeS003G009082P00LogP3 * (q11EdgeS003G009082P00LogY ^ 2)) = N3.frac (474313153482948353499175244230139347802835086520569353319350783211442954679290770410666401) (965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474313153482948353499175244230139347802835086520569353319350783211442954679290770410666401 : Int) * 965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001 = (474313153482948353499175244230139347802835086520569353319350783211442954679290770410666401 : Int) * 965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001 := rfl
  have hBridge19 : (q11EdgeS003G009082P00LogP3 * (q11EdgeS003G009082P00LogY ^ 2)) = q11EdgeS003G009082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 3 q11EdgeS003G009082P00LogP3 q11EdgeS003G009082P00LogP4 q11EdgeS003G009082P00LogP3_exact hBridge19
theorem q11EdgeS003G009082P00LogP5_exact : (q11EdgeS003G009082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P00LogP5 := by
  have hBridge1 : q11EdgeS003G009082P00LogP5 = N3.frac (12447480673625439184701596035605391717879255252197545389832639794774010576843493676085486072044227384906162233001) (5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001) := rfl
  have hBridge2 : q11EdgeS003G009082P00LogP4 = N3.frac (474313153482948353499175244230139347802835086520569353319350783211442954679290770410666401) (965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001) := rfl
  have hBridge3 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt4 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge8 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge10 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge9.trans hBridge8
  have hInt11 : (965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474313153482948353499175244230139347802835086520569353319350783211442954679290770410666401 : Int) * (26243169902040105326601 : Int) * (5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001 : Int) = (12447480673625439184701596035605391717879255252197545389832639794774010576843493676085486072044227384906162233001 : Int) * 965602426060023406999188879417023034659079569014498858259036707819060867670011392068842670548548001 * 5574418715139942983637001 := rfl
  have hBridge15 : (q11EdgeS003G009082P00LogP4 * (q11EdgeS003G009082P00LogY ^ 2)) = N3.frac (12447480673625439184701596035605391717879255252197545389832639794774010576843493676085486072044227384906162233001) (5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12447480673625439184701596035605391717879255252197545389832639794774010576843493676085486072044227384906162233001 : Int) * 5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001 = (12447480673625439184701596035605391717879255252197545389832639794774010576843493676085486072044227384906162233001 : Int) * 5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001 := rfl
  have hBridge19 : (q11EdgeS003G009082P00LogP4 * (q11EdgeS003G009082P00LogY ^ 2)) = q11EdgeS003G009082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 4 q11EdgeS003G009082P00LogP4 q11EdgeS003G009082P00LogP5 q11EdgeS003G009082P00LogP4_exact hBridge19
theorem q11EdgeS003G009082P00LogP6_exact : (q11EdgeS003G009082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P00LogP6 := by
  have hBridge1 : q11EdgeS003G009082P00LogP6 = N3.frac (326661350170313021111267727658206456951302867764248130515706816660250531145748232711944901986452558242528736162409324109993996565359601) (30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001) := rfl
  have hBridge2 : q11EdgeS003G009082P00LogP5 = N3.frac (12447480673625439184701596035605391717879255252197545389832639794774010576843493676085486072044227384906162233001) (5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001) := rfl
  have hBridge3 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hInt4 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge8 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge10 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge9.trans hBridge8
  have hInt11 : (5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12447480673625439184701596035605391717879255252197545389832639794774010576843493676085486072044227384906162233001 : Int) * (26243169902040105326601 : Int) * (30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001 : Int) = (326661350170313021111267727658206456951302867764248130515706816660250531145748232711944901986452558242528736162409324109993996565359601 : Int) * 5382672235213527477824306802870082034637602614015983614848418226955228305272413392209518396713166604283733618560722608185001 * 5574418715139942983637001 := rfl
  have hBridge15 : (q11EdgeS003G009082P00LogP5 * (q11EdgeS003G009082P00LogY ^ 2)) = N3.frac (326661350170313021111267727658206456951302867764248130515706816660250531145748232711944901986452558242528736162409324109993996565359601) (30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326661350170313021111267727658206456951302867764248130515706816660250531145748232711944901986452558242528736162409324109993996565359601 : Int) * 30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001 = (326661350170313021111267727658206456951302867764248130515706816660250531145748232711944901986452558242528736162409324109993996565359601 : Int) * 30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001 := rfl
  have hBridge19 : (q11EdgeS003G009082P00LogP5 * (q11EdgeS003G009082P00LogY ^ 2)) = q11EdgeS003G009082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00LogY ^ 2) 5 q11EdgeS003G009082P00LogP5 q11EdgeS003G009082P00LogP6 q11EdgeS003G009082P00LogP5_exact hBridge19
def q11EdgeS003G009082P00LogPositive : QI := ⟨((1675366472413 : Rat) / 1099511627776), ((1675366472415 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P00LogPositive_exact : logPos q11EdgeS003G009082P00LogArgument q11EdgeS003G009082P00LogK = q11EdgeS003G009082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P00LogArgument q11EdgeS003G009082P00LogK q11EdgeS003G009082P00LogDown q11EdgeS003G009082P00LogUp q11EdgeS003G009082P00LogY q11EdgeS003G009082P00LogH0 q11EdgeS003G009082P00LogP6 q11EdgeS003G009082P00LogPositive
    q11EdgeS003G009082P00LogDown_exact q11EdgeS003G009082P00LogUp_exact q11EdgeS003G009082P00LogY_exact q11EdgeS003G009082P00LogH0_exact q11EdgeS003G009082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P00LogDown = N3.frac (1261509065725) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P00LogUp = N3.frac (630754532863) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082P00LogY = N3.frac (161997437949) (2361020693501) := rfl
  have hBridge7 : q11EdgeS003G009082P00LogH0 = N3.frac (2075590054261828381683904335228116685458716389696864856963575342483247598715855527493569806784827718156049616237107635994700012) (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385) := rfl
  have hBridge8 : q11EdgeS003G009082P00LogP6 = N3.frac (326661350170313021111267727658206456951302867764248130515706816660250531145748232711944901986452558242528736162409324109993996565359601) (30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1261509065725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261509065724 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2361020693501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2361020693500 rfl
  have hInt15 : (0 : Int) * 2361020693501 ≤ (161997437949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161997437949 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G009082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161997437949 : Int) * (2075590054261828381683904335228116685458716389696864856963575342483247598715855527493569806784827718156049616237107635994700012 : Int) * (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 : Int) = (336240271022842086261125380678168927512729958941107167585795557097116326444975057897588238271125047466639908405336107133285494086839555388 : Int) * 2361020693501 * 2072328810557208078962358119104981583335477006396153691716641017377762897529879156000664582734569142649237443145878204151225385 := rfl
  have hBridge21 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0) = N3.frac (336240271022842086261125380678168927512729958941107167585795557097116326444975057897588238271125047466639908405336107133285494086839555388) (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (336240271022842086261125380678168927512729958941107167585795557097116326444975057897588238271125047466639908405336107133285494086839555388 : Int) * (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 : Int) = (672480542045684172522250761356337855025459917882214335171591114194232652889950115795176476542250094933279816810672214266570988173679110776 : Int) * 1 * 4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) = N3.frac (672480542045684172522250761356337855025459917882214335171591114194232652889950115795176476542250094933279816810672214266570988173679110776) (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (70843060658141007648307451025261623231223959111671007291791077413960894553089434426705923431076799583828164163298530947970863649732846554383111776130671514515501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161997437949 : Int) * (326661350170313021111267727658206456951302867764248130515706816660250531145748232711944901986452558242528736162409324109993996565359601 : Int) * (70843060658141007648307451025261623231223959111671007291791077413960894553089434426705923431076799583828164163298530947970863649732846554383111776130671514515501 : Int) = (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349 : Int) * 2361020693501 * 30005268845438436806086389597523253068271523753420560931664556311958148450162017302223938095176451974512517211583693572044196043875463117934436822001 := rfl
  have hBridge31 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) = N3.frac (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349) (70843060658141007648307451025261623231223959111671007291791077413960894553089434426705923431076799583828164163298530947970863649732846554383111776130671514515501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2361020693501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (161997437949 : Int) * (161997437949 : Int) * (5574418715139942983637001 : Int) = (26243169902040105326601 : Int) * 2361020693501 * 2361020693501 := rfl
  have hBridge36 : (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) = N3.frac (26243169902040105326601) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G009082P00LogY ^ 2) = (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogY) := pow_two q11EdgeS003G009082P00LogY
  have hBridge38 : (q11EdgeS003G009082P00LogY ^ 2) = N3.frac (26243169902040105326601) (5574418715139942983637001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5574418715139942983637001 - (26243169902040105326601 : Int) * 1) * (5574418715139942983637001 : Int) = (5548175545237902878310400 : Int) * 1 * 5574418715139942983637001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2)) = N3.frac (5548175545237902878310400) (5574418715139942983637001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (70843060658141007648307451025261623231223959111671007291791077413960894553089434426705923431076799583828164163298530947970863649732846554383111776130671514515501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5574418715139942983637001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (70509546695118684764153030484724094604058928093399978949369552511044656853006146105719981089425091126468143522809768392322426445754598438814676188306373764710400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5548175545237902878310400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349 : Int) * 5574418715139942983637001 * (70509546695118684764153030484724094604058928093399978949369552511044656853006146105719981089425091126468143522809768392322426445754598438814676188306373764710400 : Int) = (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349 : Int) * 70843060658141007648307451025261623231223959111671007291791077413960894553089434426705923431076799583828164163298530947970863649732846554383111776130671514515501 * (5548175545237902878310400 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))) = N3.frac (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349) (70509546695118684764153030484724094604058928093399978949369552511044656853006146105719981089425091126468143522809768392322426445754598438814676188306373764710400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70509546695118684764153030484724094604058928093399978949369552511044656853006146105719981089425091126468143522809768392322426445754598438814676188306373764710400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349 : Int) * (35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200 : Int) = (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349 : Int) * 1 * 70509546695118684764153030484724094604058928093399978949369552511044656853006146105719981089425091126468143522809768392322426445754598438814676188306373764710400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2)))) = N3.frac (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349) (35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G009082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G009082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G009082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G009082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((630754532863 : Int) * 1099511627776 - (1261509065725 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G009082P00LogUp - q11EdgeS003G009082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1261509065725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1261509065725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1261509065725 : Int) = (1 : Int) * 1099511627776 * (1261509065725 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G009082P00LogUp - q11EdgeS003G009082P00LogDown) / q11EdgeS003G009082P00LogDown) = N3.frac (1) (1261509065725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((672480542045684172522250761356337855025459917882214335171591114194232652889950115795176476542250094933279816810672214266570988173679110776 : Int) * 35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200 - (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349 : Int) * 4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885) * (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) = (373104009802615350824952936996788813824831591621839595091913319707762089409712190734847808160839736833906204469910664477543044775978419487869082524316509026114167 : Int) * 4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 * 35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) = N3.frac (373104009802615350824952936996788813824831591621839595091913319707762089409712190734847808160839736833906204469910664477543044775978419487869082524316509026114167) (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G009082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((373104009802615350824952936996788813824831591621839595091913319707762089409712190734847808160839736833906204469910664477543044775978419487869082524316509026114167 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400) * (51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 : Int) = (78894863297696637281868715042075066858238959131972314806697730165083502425179815264847437254654648316035565650167385191423897357486330717877121971948925825718179753285279053147 : Int) * 2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) + ((q11EdgeS003G009082P00LogK : Rat) * L2.lo)) = N3.frac (78894863297696637281868715042075066858238959131972314806697730165083502425179815264847437254654648316035565650167385191423897357486330717877121971948925825718179753285279053147) (51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((672480542045684172522250761356337855025459917882214335171591114194232652889950115795176476542250094933279816810672214266570988173679110776 : Int) * 35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200 + (52918301804551844219379320736036531590599826035344538883857468401795254834077641203929706250657235142526357429319296868847782109359361085868898349 : Int) * 4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885) * (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) = (373104009802623500243430837980798598240224941247704547465122762766750203459846067204092256117585142008668805684122613536587159947696222046313923865923732836459913 : Int) * 4892811205463881868826066734843561575310560946378086201955805134031507948821942484769413658744861228184137584405097416674806615571655722885 * 35254773347559342382076515242362047302029464046699989474684776255522328426503073052859990544712545563234071761404884196161213222877299219407338094153186882355200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) = N3.frac (373104009802623500243430837980798598240224941247704547465122762766750203459846067204092256117585142008668805684122613536587159947696222046313923865923732836459913) (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1261509065725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((373104009802623500243430837980798598240224941247704547465122762766750203459846067204092256117585142008668805684122613536587159947696222046313923865923732836459913 : Int) * 1261509065725 + (1 : Int) * 2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400) * (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) = (373104009804775381368598936196306086858563921153457748136673092611329432570938723667324694870791169248646265742553002210223955648976209705168805726978433766401417 : Int) * 2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 * 1261509065725 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) + ((q11EdgeS003G009082P00LogUp - q11EdgeS003G009082P00LogDown) / q11EdgeS003G009082P00LogDown)) = N3.frac (373104009804775381368598936196306086858563921153457748136673092611329432570938723667324694870791169248646265742553002210223955648976209705168805726978433766401417) (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G009082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((373104009804775381368598936196306086858563921153457748136673092611329432570938723667324694870791169248646265742553002210223955648976209705168805726978433766401417 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400) * (51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 : Int) = (78894863297737836595014833860263570347934929912896957528432202637594014615814122906369412300576601625378531726379849900694736246117276731966869401586549208669458059607369026213 : Int) * 2714617547762069363419891673661877642256268731595899189550727771675219288840736625070219271942866008369023525628176083104413418161552039894365033249795389941350400 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) + ((q11EdgeS003G009082P00LogUp - q11EdgeS003G009082P00LogDown) / q11EdgeS003G009082P00LogDown)) + ((q11EdgeS003G009082P00LogK : Rat) * L2.hi)) = N3.frac (78894863297737836595014833860263570347934929912896957528432202637594014615814122906369412300576601625378531726379849900694736246117276731966869401586549208669458059607369026213) (51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1675366472413 : Int) * 51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 ≤ (78894863297696637281868715042075066858238959131972314806697730165083502425179815264847437254654648316035565650167385191423897357486330717877121971948925825718179753285279053147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38702167643599201562584078685771963078191650044471882353875359444117742035882986819079542164769485807115197467981790008050098192529764485873093061836331266463255424053985411072 rfl
  have hInt114 : (78894863297696637281868715042075066858238959131972314806697730165083502425179815264847437254654648316035565650167385191423897357486330717877121971948925825718179753285279053147 : Int) * 1099511627776 < ((1675366472413 : Int)+1) * 51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13075053039728842631063147145486384285399901385198436050336214570073299697682088579751239236728660409640164577843712065322044945622396919582782969081702141536744575946014588927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) + ((q11EdgeS003G009082P00LogK : Rat) * L2.lo))) = N3.frac (1675366472413) 1099511627776 := root129_rdn_cert (1675366472413 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1675366472415 : Int)-1) * 51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 < (78894863297737836595014833860263570347934929912896957528432202637594014615814122906369412300576601625378531726379849900694736246117276731966869401586549208669458059607369026213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32224070820813414892083720419586892397587907980302406252360457425745917182900180236347994572426039102674580733490952422332187132974830393992528631718115342660753456179642892287 rfl
  have hInt118 : (78894863297737836595014833860263570347934929912896957528432202637594014615814122906369412300576601625378531726379849900694736246117276731966869401586549208669458059607369026213 : Int) * 1099511627776 ≤ (1675366472415 : Int) * 51777220683328044193647225831258347363591551429670318404211574014191041733565075398830781401498146216755362045825502073372143138152161405455876030918033408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19553149862514629301563505411671454966003643449367912151851116588445124550664895162482786829072107114080781312334549651039956005177331011463347399199918065339246543820357107712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) + ((q11EdgeS003G009082P00LogUp - q11EdgeS003G009082P00LogDown) / q11EdgeS003G009082P00LogDown)) + ((q11EdgeS003G009082P00LogK : Rat) * L2.hi))) = N3.frac (1675366472415) 1099511627776 := root129_rup_cert (1675366472415 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G009082P00LogPositive.lo = N3.frac (1675366472413) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G009082P00LogPositive.hi = N3.frac (1675366472415) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1675366472413 : Int) * 1099511627776 = (1675366472413 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) + ((q11EdgeS003G009082P00LogK : Rat) * L2.lo))) = q11EdgeS003G009082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1675366472415 : Int) * 1099511627776 = (1675366472415 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P00LogY * q11EdgeS003G009082P00LogP6) / ((1 : Rat) - (q11EdgeS003G009082P00LogY ^ 2))))) + ((q11EdgeS003G009082P00LogUp - q11EdgeS003G009082P00LogDown) / q11EdgeS003G009082P00LogDown)) + ((q11EdgeS003G009082P00LogK : Rat) * L2.hi))) = q11EdgeS003G009082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G009082P00LogValue : QI := ⟨((1675366472413 : Rat) / 1099511627776), ((1675366472415 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P00LogValue_exact : logI q11EdgeS003G009082P00LogArgument = q11EdgeS003G009082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P00LogArgument q11EdgeS003G009082P00LogK q11EdgeS003G009082P00LogPositive q11EdgeS003G009082P00LogValue q11EdgeS003G009082P00LogK_exact q11EdgeS003G009082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P00LogArgument = N3.frac (117187610399958112900051560848470712613188641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (117187610399958112900051560848470712613188641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117187610399958112900051560848470712613188640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P00LogPositive.lo = N3.frac (1675366472413) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G009082P00LogPositive.hi = N3.frac (1675366472415) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G009082P00LogValue.lo = N3.frac (1675366472413) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G009082P00LogValue.hi = N3.frac (1675366472415) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1675366472413 : Int) * 1099511627776 = (1675366472413 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G009082P00LogPositive.lo = q11EdgeS003G009082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1675366472415 : Int) * 1099511627776 = (1675366472415 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G009082P00LogPositive.hi = q11EdgeS003G009082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P00AtanMagnitude : Rat := ((10760713590519050165871 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082P00AtanReduced : Rat := ((1180954454150000000000 : Rat) / 10760713590519050165871)
def q11EdgeS003G009082P00AtanRatio : Rat := ((1180954454150000000000 : Rat) / 10760713590519050165871)
def q11EdgeS003G009082P00AtanDown : Rat := ((15083492643 : Rat) / 137438953472)
def q11EdgeS003G009082P00AtanUp : Rat := ((120667941145 : Rat) / 1099511627776)
def q11EdgeS003G009082P00AtanIndex : Nat := 0
theorem q11EdgeS003G009082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P00AtanArgument = q11EdgeS003G009082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P00AtanArgument = N3.frac (10760713590519050165871) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (10760713590519050165871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10760713590519050165871 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P00AtanMagnitude = N3.frac (10760713590519050165871) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10760713590519050165871 : Int) * 1180954454150000000000 = (10760713590519050165871 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082P00AtanArgument = q11EdgeS003G009082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P00AtanMagnitude = q11EdgeS003G009082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P00AtanMagnitude = N3.frac (10760713590519050165871) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (10760713590519050165871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9579759136369050165870 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (10760713590519050165871 : Int) = (1180954454150000000000 : Int) * 1 * (10760713590519050165871 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P00AtanMagnitude) = N3.frac (1180954454150000000000) (10760713590519050165871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P00AtanReduced = N3.frac (1180954454150000000000) (10760713590519050165871) := rfl
  have hInt14 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 10760713590519050165871 = (1180954454150000000000 : Int) * 10760713590519050165871 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P00AtanMagnitude) = q11EdgeS003G009082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P00AtanIndex_exact : atIdx q11EdgeS003G009082P00AtanReduced = q11EdgeS003G009082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P00AtanReduced = N3.frac (1180954454150000000000) (10760713590519050165871) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10760713590519050165871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10760713590519050165870 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1180954454150000000000 : Int) * 8 < (1 : Int) * 10760713590519050165871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313077957319050165870 rfl
  have hBridge13 : q11EdgeS003G009082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082P00AtanIndex]
theorem q11EdgeS003G009082P00AtanRatio_exact : (q11EdgeS003G009082P00AtanReduced - (q11EdgeS003G009082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P00AtanReduced * ((q11EdgeS003G009082P00AtanIndex : Rat) / 4)) = q11EdgeS003G009082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P00AtanReduced = N3.frac (1180954454150000000000) (10760713590519050165871) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 1 - (0 : Int) * 10760713590519050165871) * (10760713590519050165871 : Int) = (1180954454150000000000 : Int) * 10760713590519050165871 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082P00AtanReduced - ((q11EdgeS003G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1180954454150000000000) (10760713590519050165871) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10760713590519050165871 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082P00AtanReduced * ((q11EdgeS003G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P00AtanReduced * ((q11EdgeS003G009082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1180954454150000000000 : Int) * 1 * (10760713590519050165871 : Int) = (1180954454150000000000 : Int) * 10760713590519050165871 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P00AtanReduced - ((q11EdgeS003G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P00AtanReduced * ((q11EdgeS003G009082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1180954454150000000000) (10760713590519050165871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P00AtanRatio = N3.frac (1180954454150000000000) (10760713590519050165871) := rfl
  have hInt35 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10760713590519050165871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1180954454150000000000 : Int) * 10760713590519050165871 = (1180954454150000000000 : Int) * 10760713590519050165871 := rfl
  have hBridge38 : ((q11EdgeS003G009082P00AtanReduced - ((q11EdgeS003G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P00AtanReduced * ((q11EdgeS003G009082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P00AtanDown_exact : rdn q11EdgeS003G009082P00AtanRatio = q11EdgeS003G009082P00AtanDown := by
  have hBridge1 : q11EdgeS003G009082P00AtanRatio = N3.frac (1180954454150000000000) (10760713590519050165871) := rfl
  have hInt2 : 0 < (10760713590519050165871 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120667941144 : Int) * 10760713590519050165871 ≤ (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3590396644294734503576 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 < ((120667941144 : Int)+1) * 10760713590519050165871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7170316946224315662294 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P00AtanRatio) = N3.frac (120667941144) 1099511627776 := root129_rdn_cert (120667941144 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120667941144 : Int) * 137438953472 = (15083492643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P00AtanRatio) = q11EdgeS003G009082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P00AtanUp_exact : rup q11EdgeS003G009082P00AtanRatio = q11EdgeS003G009082P00AtanUp := by
  have hBridge1 : q11EdgeS003G009082P00AtanRatio = N3.frac (1180954454150000000000) (10760713590519050165871) := rfl
  have hInt2 : 0 < (10760713590519050165871 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120667941145 : Int)-1) * 10760713590519050165871 < (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3590396644294734503575 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 ≤ (120667941145 : Int) * 10760713590519050165871 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7170316946224315662295 rfl
  have hBridge5 : (rup q11EdgeS003G009082P00AtanRatio) = N3.frac (120667941145) 1099511627776 := root129_rup_cert (120667941145 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P00AtanUp = N3.frac (120667941145) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120667941145 : Int) * 1099511627776 = (120667941145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P00AtanRatio) = q11EdgeS003G009082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P00AtanH0 : Rat := ((922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G009082P00AtanH1 : Rat := ((48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G009082P00AtanH2 : Rat := ((514555547310861393147564695542785863443830225825659417646326227824533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G009082P00AtanH3 : Rat := ((3888525340544658474610334712124867538817109175 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G009082P00AtanH4 : Rat := ((205736519493461473273583 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G009082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P00AtanP1 : Rat := ((227511750311435125449 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G009082P00AtanP2 : Rat := ((51761596529772800901734888863434367451601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G009082P00AtanP3 : Rat := ((11776371425402916344245597913675369383980539068017319870893849 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G009082P00AtanP4 : Rat := ((2679262875310987664787294608177212475957335746069382509759453207922336347077463201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G009082P00AtanP5 : Rat := ((609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G009082P00AtanP6 : Rat := ((138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G009082P00AtanH6_exact : hsum (-q11EdgeS003G009082P00AtanDown ^ 2) 6 0 = q11EdgeS003G009082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge8 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (-227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P00AtanH5_exact : hsum (-q11EdgeS003G009082P00AtanDown ^ 2) 5 1 = q11EdgeS003G009082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge8 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (-227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-227511750311435125449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH6)) = q11EdgeS003G009082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P00AtanDown ^ 2) 5 0 q11EdgeS003G009082P00AtanH6 q11EdgeS003G009082P00AtanH5 q11EdgeS003G009082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_372c79460e65c1db : q11EdgeS003G009082P00AtanH4 = N3.frac (205736519493461473273583) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanH4_exact : hsum (-q11EdgeS003G009082P00AtanDown ^ 2) 4 2 = q11EdgeS003G009082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge8 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (-227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P00AtanH4 = N3.frac (205736519493461473273583) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_372c79460e65c1db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-227511750311435125449 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-227511750311435125449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH5) = N3.frac (-227511750311435125449) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-227511750311435125449 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205736519493461473273583 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH5)) = N3.frac (205736519493461473273583) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205736519493461473273583 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205736519493461473273583 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH5)) = q11EdgeS003G009082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P00AtanDown ^ 2) 4 1 q11EdgeS003G009082P00AtanH5 q11EdgeS003G009082P00AtanH4 q11EdgeS003G009082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d906385cd1ec1131 : q11EdgeS003G009082P00AtanH3 = N3.frac (3888525340544658474610334712124867538817109175) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanH3_exact : hsum (-q11EdgeS003G009082P00AtanDown ^ 2) 3 3 = q11EdgeS003G009082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge8 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (-227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P00AtanH3 = N3.frac (3888525340544658474610334712124867538817109175) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d906385cd1ec1131
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P00AtanH4 = N3.frac (205736519493461473273583) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_372c79460e65c1db
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-227511750311435125449 : Int) * (205736519493461473273583 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-5200830628104456899993100551606298033634863 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH4) = N3.frac (-5200830628104456899993100551606298033634863) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-5200830628104456899993100551606298033634863 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3888525340544658474610334712124867538817109175 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH4)) = N3.frac (3888525340544658474610334712124867538817109175) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3888525340544658474610334712124867538817109175 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3888525340544658474610334712124867538817109175 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH4)) = q11EdgeS003G009082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P00AtanDown ^ 2) 3 2 q11EdgeS003G009082P00AtanH4 q11EdgeS003G009082P00AtanH3 q11EdgeS003G009082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ba743bfef8612d3 : q11EdgeS003G009082P00AtanH2 = N3.frac (514555547310861393147564695542785863443830225825659417646326227824533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanH2_exact : hsum (-q11EdgeS003G009082P00AtanDown ^ 2) 2 4 = q11EdgeS003G009082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge8 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (-227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P00AtanH2 = N3.frac (514555547310861393147564695542785863443830225825659417646326227824533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4ba743bfef8612d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P00AtanH3 = N3.frac (3888525340544658474610334712124867538817109175) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d906385cd1ec1131
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-227511750311435125449 : Int) * (3888525340544658474610334712124867538817109175 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-884685206357684579955068976468405404736960861649320522983653894575 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH3) = N3.frac (-884685206357684579955068976468405404736960861649320522983653894575) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-884685206357684579955068976468405404736960861649320522983653894575 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (514555547310861393147564695542785863443830225825659417646326227824533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH3)) = N3.frac (514555547310861393147564695542785863443830225825659417646326227824533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (514555547310861393147564695542785863443830225825659417646326227824533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (514555547310861393147564695542785863443830225825659417646326227824533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH3)) = q11EdgeS003G009082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P00AtanDown ^ 2) 2 3 q11EdgeS003G009082P00AtanH3 q11EdgeS003G009082P00AtanH2 q11EdgeS003G009082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64c75ee144ea1d51 : q11EdgeS003G009082P00AtanH1 = N3.frac (48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanH1_exact : hsum (-q11EdgeS003G009082P00AtanDown ^ 2) 1 5 = q11EdgeS003G009082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge8 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (-227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P00AtanH1 = N3.frac (48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_64c75ee144ea1d51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P00AtanH2 = N3.frac (514555547310861393147564695542785863443830225825659417646326227824533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4ba743bfef8612d3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-227511750311435125449 : Int) * (514555547310861393147564695542785863443830225825659417646326227824533 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-117067433201152540989677424696319131592577847909064018557768801501090088839262389214840317 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH2) = N3.frac (-117067433201152540989677424696319131592577847909064018557768801501090088839262389214840317) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-117067433201152540989677424696319131592577847909064018557768801501090088839262389214840317 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH2)) = N3.frac (48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH2)) = q11EdgeS003G009082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P00AtanDown ^ 2) 1 4 q11EdgeS003G009082P00AtanH2 q11EdgeS003G009082P00AtanH1 q11EdgeS003G009082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32f155dc55c4265e : q11EdgeS003G009082P00AtanH0 = N3.frac (922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanH0_exact : hsum (-q11EdgeS003G009082P00AtanDown ^ 2) 0 6 = q11EdgeS003G009082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge8 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (-227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P00AtanH0 = N3.frac (922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_32f155dc55c4265e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P00AtanH1 = N3.frac (48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_64c75ee144ea1d51
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-227511750311435125449 : Int) * (48664975880945113827865442103261704605523224678859398975258823158086529759037502324893478409 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-3690617947179199123127188770367203225368934632743065466984310405909755558129495074622833371489211784622962643547 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH1) = N3.frac (-3690617947179199123127188770367203225368934632743065466984310405909755558129495074622833371489211784622962643547) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-3690617947179199123127188770367203225368934632743065466984310405909755558129495074622833371489211784622962643547 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH1)) = N3.frac (922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P00AtanDown ^ 2)) * q11EdgeS003G009082P00AtanH1)) = q11EdgeS003G009082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P00AtanDown ^ 2) 0 5 q11EdgeS003G009082P00AtanH1 q11EdgeS003G009082P00AtanH0 q11EdgeS003G009082P00AtanH1_exact hBridge33
theorem q11EdgeS003G009082P00AtanP0_exact : (q11EdgeS003G009082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1fd96f03348c242f : q11EdgeS003G009082P00AtanP1 = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanP1_exact : (q11EdgeS003G009082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P00AtanP1 = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1fd96f03348c242f
  have hBridge2 : q11EdgeS003G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge10 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (227511750311435125449 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P00AtanP0 * (q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227511750311435125449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (227511750311435125449 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P00AtanP0 * (q11EdgeS003G009082P00AtanDown ^ 2)) = q11EdgeS003G009082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00AtanDown ^ 2) 0 q11EdgeS003G009082P00AtanP0 q11EdgeS003G009082P00AtanP1 q11EdgeS003G009082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3665c045eca58cdf : q11EdgeS003G009082P00AtanP2 = N3.frac (51761596529772800901734888863434367451601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanP2_exact : (q11EdgeS003G009082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P00AtanP2 = N3.frac (51761596529772800901734888863434367451601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3665c045eca58cdf
  have hBridge2 : q11EdgeS003G009082P00AtanP1 = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1fd96f03348c242f
  have hBridge3 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge10 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227511750311435125449 : Int) * (227511750311435125449 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (51761596529772800901734888863434367451601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P00AtanP1 * (q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (51761596529772800901734888863434367451601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51761596529772800901734888863434367451601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (51761596529772800901734888863434367451601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P00AtanP1 * (q11EdgeS003G009082P00AtanDown ^ 2)) = q11EdgeS003G009082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00AtanDown ^ 2) 1 q11EdgeS003G009082P00AtanP1 q11EdgeS003G009082P00AtanP2 q11EdgeS003G009082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_12d5f779a837ed1e : q11EdgeS003G009082P00AtanP3 = N3.frac (11776371425402916344245597913675369383980539068017319870893849) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanP3_exact : (q11EdgeS003G009082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P00AtanP3 = N3.frac (11776371425402916344245597913675369383980539068017319870893849) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_12d5f779a837ed1e
  have hBridge2 : q11EdgeS003G009082P00AtanP2 = N3.frac (51761596529772800901734888863434367451601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3665c045eca58cdf
  have hBridge3 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge10 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51761596529772800901734888863434367451601 : Int) * (227511750311435125449 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (11776371425402916344245597913675369383980539068017319870893849 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P00AtanP2 * (q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (11776371425402916344245597913675369383980539068017319870893849) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11776371425402916344245597913675369383980539068017319870893849 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (11776371425402916344245597913675369383980539068017319870893849 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P00AtanP2 * (q11EdgeS003G009082P00AtanDown ^ 2)) = q11EdgeS003G009082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00AtanDown ^ 2) 2 q11EdgeS003G009082P00AtanP2 q11EdgeS003G009082P00AtanP3 q11EdgeS003G009082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b540236fdbae0280 : q11EdgeS003G009082P00AtanP4 = N3.frac (2679262875310987664787294608177212475957335746069382509759453207922336347077463201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanP4_exact : (q11EdgeS003G009082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P00AtanP4 = N3.frac (2679262875310987664787294608177212475957335746069382509759453207922336347077463201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b540236fdbae0280
  have hBridge2 : q11EdgeS003G009082P00AtanP3 = N3.frac (11776371425402916344245597913675369383980539068017319870893849) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_12d5f779a837ed1e
  have hBridge3 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge10 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11776371425402916344245597913675369383980539068017319870893849 : Int) * (227511750311435125449 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2679262875310987664787294608177212475957335746069382509759453207922336347077463201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P00AtanP3 * (q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (2679262875310987664787294608177212475957335746069382509759453207922336347077463201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2679262875310987664787294608177212475957335746069382509759453207922336347077463201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2679262875310987664787294608177212475957335746069382509759453207922336347077463201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P00AtanP3 * (q11EdgeS003G009082P00AtanDown ^ 2)) = q11EdgeS003G009082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00AtanDown ^ 2) 3 q11EdgeS003G009082P00AtanP3 q11EdgeS003G009082P00AtanP4 q11EdgeS003G009082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fd1d10d7dd726fbd : q11EdgeS003G009082P00AtanP5 = N3.frac (609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanP5_exact : (q11EdgeS003G009082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P00AtanP5 = N3.frac (609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fd1d10d7dd726fbd
  have hBridge2 : q11EdgeS003G009082P00AtanP4 = N3.frac (2679262875310987664787294608177212475957335746069382509759453207922336347077463201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b540236fdbae0280
  have hBridge3 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge10 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2679262875310987664787294608177212475957335746069382509759453207922336347077463201 : Int) * (227511750311435125449 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P00AtanP4 * (q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P00AtanP4 * (q11EdgeS003G009082P00AtanDown ^ 2)) = q11EdgeS003G009082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00AtanDown ^ 2) 4 q11EdgeS003G009082P00AtanP4 q11EdgeS003G009082P00AtanP5 q11EdgeS003G009082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c8192f3e3fb2fc5f : q11EdgeS003G009082P00AtanP6 = N3.frac (138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanP6_exact : (q11EdgeS003G009082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P00AtanP6 = N3.frac (138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c8192f3e3fb2fc5f
  have hBridge2 : q11EdgeS003G009082P00AtanP5 = N3.frac (609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fd1d10d7dd726fbd
  have hBridge3 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15083492643 : Int) * (15083492643 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (227511750311435125449 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P00AtanDown ^ 2) = (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanDown) := pow_two q11EdgeS003G009082P00AtanDown
  have hBridge10 : (q11EdgeS003G009082P00AtanDown ^ 2) = N3.frac (227511750311435125449) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (609563786306451167527496662343084576725877849598701590663695428962426383035139339321353906524116102249 : Int) * (227511750311435125449 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P00AtanP5 * (q11EdgeS003G009082P00AtanDown ^ 2)) = N3.frac (138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P00AtanP5 * (q11EdgeS003G009082P00AtanDown ^ 2)) = q11EdgeS003G009082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P00AtanDown ^ 2) 5 q11EdgeS003G009082P00AtanP5 q11EdgeS003G009082P00AtanP6 q11EdgeS003G009082P00AtanP5_exact hBridge19
def q11EdgeS003G009082P00AtanSeries : QI := ⟨((3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Rat) / (5005 * 2 ^ 481)), ((3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G009082P00AtanShifted : QI := ⟨((3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Rat) / (5005 * 2 ^ 481)), ((3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G009082P00AtanPositive : QI := ⟨((871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321 : Rat) / (95462799072265625 * 2 ^ 481)), ((871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS003G009082P00AtanValue : QI := ⟨((401730467601 : Rat) / 274877906944), ((803460935203 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a08582a26cbf8c98 : q11EdgeS003G009082P00AtanSeries.lo = N3.frac (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_380bc05777347117 : q11EdgeS003G009082P00AtanSeries.hi = N3.frac (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanSeries_exact : atser q11EdgeS003G009082P00AtanRatio = q11EdgeS003G009082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P00AtanRatio q11EdgeS003G009082P00AtanDown q11EdgeS003G009082P00AtanUp q11EdgeS003G009082P00AtanH0 q11EdgeS003G009082P00AtanP6 q11EdgeS003G009082P00AtanSeries
    q11EdgeS003G009082P00AtanDown_exact q11EdgeS003G009082P00AtanUp_exact q11EdgeS003G009082P00AtanH0_exact q11EdgeS003G009082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P00AtanDown = N3.frac (15083492643) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G009082P00AtanUp = N3.frac (120667941145) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082P00AtanH0 = N3.frac (922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_32f155dc55c4265e
  have hBridge7 : q11EdgeS003G009082P00AtanP6 = N3.frac (138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c8192f3e3fb2fc5f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (15083492643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15083492643 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15083492643 : Int) * (922198809885576812640021641707861026447220153448872960360658082210948330503053737676505859751722001698687082294693 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (13909978964292453525267155840061303747683073612347406374241616809667328317195943541277228049511488619203380108551137423443599 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanH0) = N3.frac (13909978964292453525267155840061303747683073612347406374241616809667328317195943541277228049511488619203380108551137423443599) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15083492643 : Int) * (138682923949046315671240986485752710642661079278678230394102992706106143739335991090820985159378904028713243597758226034801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (2091822863095168609293419026337913435295886191242382834913711481066834680269374931323511874481503881366499270563453053688651945469043 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanP6) = N3.frac (2091822863095168609293419026337913435295886191242382834913711481066834680269374931323511874481503881366499270563453053688651945469043) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2091822863095168609293419026337913435295886191242382834913711481066834680269374931323511874481503881366499270563453053688651945469043 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (2091822863095168609293419026337913435295886191242382834913711481066834680269374931323511874481503881366499270563453053688651945469043 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanP6) / (13 : Rat)) = N3.frac (2091822863095168609293419026337913435295886191242382834913711481066834680269374931323511874481503881366499270563453053688651945469043) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13909978964292453525267155840061303747683073612347406374241616809667328317195943541277228049511488619203380108551137423443599 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (2091822863095168609293419026337913435295886191242382834913711481066834680269374931323511874481503881366499270563453053688651945469043 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanH0) - ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanP6) / (13 : Rat))) = N3.frac (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13909978964292453525267155840061303747683073612347406374241616809667328317195943541277228049511488619203380108551137423443599 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (2091822863095168609293419026337913435295886191242382834913711481066834680269374931323511874481503881366499270563453053688651945469043 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3415776958797423559915304921282430178128728598488866717911501667534374126151965161287903336722326720355290651822169739811249780289035984612038840563 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanH0) + ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanP6) / (13 : Rat))) = N3.frac (3415776958797423559915304921282430178128728598488866717911501667534374126151965161287903336722326720355290651822169739811249780289035984612038840563) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((120667941145 : Int) * 137438953472 - (15083492643 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G009082P00AtanUp - q11EdgeS003G009082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3415776958797423559915304921282430178128728598488866717911501667534374126151965161287903336722326720355290651822169739811249780289035984612038840563 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanH0) + ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P00AtanUp - q11EdgeS003G009082P00AtanDown)) = N3.frac (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082P00AtanSeries.lo = N3.frac (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a08582a26cbf8c98
  have hBridge52 : q11EdgeS003G009082P00AtanSeries.hi = N3.frac (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_380bc05777347117
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanH0) - ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanP6) / (13 : Rat))) = q11EdgeS003G009082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanH0) + ((q11EdgeS003G009082P00AtanDown * q11EdgeS003G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P00AtanUp - q11EdgeS003G009082P00AtanDown)) = q11EdgeS003G009082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_772353ea04b0d1ea : q11EdgeS003G009082P00AtanShifted.lo = N3.frac (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c00f028ee4cd26e7 : q11EdgeS003G009082P00AtanShifted.hi = N3.frac (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanShifted_exact : atanS q11EdgeS003G009082P00AtanReduced = q11EdgeS003G009082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P00AtanReduced q11EdgeS003G009082P00AtanRatio q11EdgeS003G009082P00AtanIndex q11EdgeS003G009082P00AtanSeries q11EdgeS003G009082P00AtanShifted
    q11EdgeS003G009082P00AtanIndex_exact q11EdgeS003G009082P00AtanRatio_exact q11EdgeS003G009082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P00AtanSeries.lo = N3.frac (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a08582a26cbf8c98
  have hBridge5 : q11EdgeS003G009082P00AtanSeries.hi = N3.frac (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_380bc05777347117
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082P00AtanSeries.lo) = N3.frac (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082P00AtanSeries.hi) = N3.frac (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082P00AtanShifted.lo = N3.frac (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_772353ea04b0d1ea
  have hBridge17 : q11EdgeS003G009082P00AtanShifted.hi = N3.frac (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c00f028ee4cd26e7
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082P00AtanSeries.lo) = q11EdgeS003G009082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082P00AtanSeries.hi) = q11EdgeS003G009082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_df96ee12794ac5ce : q11EdgeS003G009082P00AtanPositive.lo = N3.frac (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e53679c9dd1c5da1 : q11EdgeS003G009082P00AtanPositive.hi = N3.frac (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P00AtanPositive_exact : atanP q11EdgeS003G009082P00AtanMagnitude = q11EdgeS003G009082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P00AtanMagnitude q11EdgeS003G009082P00AtanReduced q11EdgeS003G009082P00AtanShifted q11EdgeS003G009082P00AtanPositive
    q11EdgeS003G009082P00AtanReduced_exact q11EdgeS003G009082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P00AtanMagnitude = N3.frac (10760713590519050165871) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (10760713590519050165871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9579759136369050165870 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P00AtanShifted.lo = N3.frac (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_772353ea04b0d1ea
  have hBridge24 : q11EdgeS003G009082P00AtanShifted.hi = N3.frac (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c00f028ee4cd26e7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3415776958825844089720769862588675222335599400789179022679001877625849582768364377202024872708635987611715547491166743097494797637140208683532718323 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P00AtanShifted.hi) = N3.frac (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3415776958795812856310721641453274245478448405143688885544245032751490568311543698584095918025207616211939893833517535372915921437695722614027677453 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P00AtanShifted.lo) = N3.frac (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P00AtanPositive.lo = N3.frac (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df96ee12794ac5ce
  have hBridge46 : q11EdgeS003G009082P00AtanPositive.hi = N3.frac (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e53679c9dd1c5da1
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P00AtanShifted.hi) = q11EdgeS003G009082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P00AtanShifted.lo) = q11EdgeS003G009082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P00AtanValue_exact : atanI q11EdgeS003G009082P00AtanArgument = q11EdgeS003G009082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P00AtanArgument q11EdgeS003G009082P00AtanMagnitude q11EdgeS003G009082P00AtanPositive q11EdgeS003G009082P00AtanValue
    q11EdgeS003G009082P00AtanMagnitude_exact q11EdgeS003G009082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P00AtanArgument = N3.frac (10760713590519050165871) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (10760713590519050165871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10760713590519050165871 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P00AtanPositive.lo = N3.frac (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_df96ee12794ac5ce
  have hBridge10 : q11EdgeS003G009082P00AtanPositive.hi = N3.frac (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e53679c9dd1c5da1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1606921870404 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10061190719480960834029617578475489453866034671958793186129813702895093309379339539534698835802931315503963135993873990238340851356810772286868599329765873156096 rfl
  have hInt13 : (871077936417977018349427167863023845608983810927791038136383036904088167759024244323823960475480050618231682049093924350650106265776704428081210318523469749015321 : Int) * 1099511627776 < ((1606921870404 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 585960518506423165068714451906799678403179471005767212751449554237053391217938734828069825617656896704780071221559232225876356348458476549108331400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P00AtanPositive.lo) = N3.frac (1606921870404) 1099511627776 := root129_rdn_cert (1606921870404 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1606921870406 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43840096853735303940807854155682456320556601087387342757175858897225266295760627095621163198319581907913502866638732379985303228114351959345347045711621990121471 rfl
  have hInt17 : (871077936418549818672270561876976413435022170321800401515622580473934145934327159600297555335773584719466060370092630803613519773277751324928405220042260541091047 : Int) * 1099511627776 ≤ (1606921870406 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 552181612372168821961936215329592711536488904590338663180403509042723218231557447271983361255140246112370531490914373836129393971700935362049852954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS003G009082P00AtanPositive.hi) = N3.frac (1606921870406) 1099511627776 := root129_rup_cert (1606921870406 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P00AtanValue.lo = N3.frac (401730467601) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G009082P00AtanValue.hi = N3.frac (803460935203) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606921870404 : Int) * 274877906944 = (401730467601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P00AtanPositive.lo) = q11EdgeS003G009082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606921870406 : Int) * 549755813888 = (803460935203 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P00AtanPositive.hi) = q11EdgeS003G009082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P00 : EV := ⟨⟨((-91007749081 : Rat) / 549755813888), ((-91007749079 : Rat) / 549755813888)⟩, ⟨((1675366472413 : Rat) / 2199023255552), ((1675366472415 : Rat) / 2199023255552)⟩, ⟨((401730467601 : Rat) / 274877906944), ((803460935203 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G009082P00AtU_exact : edge q11EdgeS003G009082P00U q11EdgeS003G009082Y = q11EdgeS003G009082P00 := by
  refine q11Edge082_exact q11EdgeS003G009082P00U q11EdgeS003G009082Y q11EdgeS003G009082P00LogArgument q11EdgeS003G009082P00AtanArgument q11EdgeS003G009082P00LogValue q11EdgeS003G009082P00AtanValue q11EdgeS003G009082P00
    q11EdgeS003G009082P00LogArgument_exact q11EdgeS003G009082P00AtanArgument_exact q11EdgeS003G009082P00LogValue_exact q11EdgeS003G009082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P00U = N3.frac (10760713590519050165871) (5053189428987880645000) := rfl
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
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (10760713590519050165871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10760713590519050165871 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P00LogValue.lo = N3.frac (1675366472413) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G009082P00LogValue.hi = N3.frac (1675366472415) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1675366472413 : Int) * (2199023255552 : Int) = (1675366472413 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.lo) = N3.frac (1675366472413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1675366472415 : Int) * (2199023255552 : Int) = (1675366472415 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.hi) = N3.frac (1675366472415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P00AtanValue.lo = N3.frac (401730467601) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G009082P00AtanValue.hi = N3.frac (803460935203) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1675366472413 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-523656783139 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.lo) - (1 : Rat)) = N3.frac (-523656783139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10760713590519050165871 : Int) * (-523656783139 : Int) * (11112081069053881216320709591040000 : Int) = (-5634920663091324299157772226049069 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5634920663091324299157772226049069) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (401730467601 : Int) * (2170328333799586175062638592 : Int) = (741289664189317523428359375 : Int) * 1010637885797576129 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P00AtanValue.lo) = N3.frac (741289664189317523428359375) (2170328333799586175062638592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5634920663091324299157772226049069 : Int) * 2170328333799586175062638592 + (741289664189317523428359375 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (-1839517582442018579204572226049069 : Int) * 11112081069053881216320709591040000 * 2170328333799586175062638592 := rfl
  have hBridge57 : ((q11EdgeS003G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P00AtanValue.lo)) = N3.frac (-1839517582442018579204572226049069) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1675366472415 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-523656783137 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.hi) - (1 : Rat)) = N3.frac (-523656783137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10760713590519050165871 : Int) * (-523656783137 : Int) * (11112081069053881216320709591040000 : Int) = (-5634920663069802871976734125717327 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5634920663069802871976734125717327) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (803460935203 : Int) * (4340656667599172350125277184 : Int) = (1482579328380480288191328125 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P00AtanValue.hi) = N3.frac (1482579328380480288191328125) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5634920663069802871976734125717327 : Int) * 4340656667599172350125277184 + (1482579328380480288191328125 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (-1839517582415773334206934125717327 : Int) * 11112081069053881216320709591040000 * 4340656667599172350125277184 := rfl
  have hBridge77 : ((q11EdgeS003G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P00AtanValue.hi)) = N3.frac (-1839517582415773334206934125717327) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-182015498162 : Int) * 11112081069053881216320709591040000 ≤ (-1839517582442018579204572226049069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6975586447734449405505206229139456 rfl
  have hInt80 : (-1839517582442018579204572226049069 : Int) * 1099511627776 < ((-182015498162 : Int)+1) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4136494621319431810815503361900543 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P00AtanValue.lo))) = N3.frac (-182015498162) 1099511627776 := root129_rdn_cert (-182015498162 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-182015498158 : Int)-1) * 11112081069053881216320709591040000 < (-1839517582415773334206934125717327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2496295289305794727653129477685247 rfl
  have hInt84 : (-1839517582415773334206934125717327 : Int) * 1099511627776 ≤ (-182015498158 : Int) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8615785779748086488667580113354752 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P00AtanValue.hi))) = N3.frac (-182015498158) 1099511627776 := root129_rup_cert (-182015498158 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P00.g.lo = N3.frac (-91007749081) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-182015498162 : Int) * 549755813888 = (-91007749081 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P00AtanValue.lo))) = q11EdgeS003G009082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P00.g.hi = N3.frac (-91007749079) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-182015498158 : Int) * 549755813888 = (-91007749079 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P00AtanValue.hi))) = q11EdgeS003G009082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P00.l.lo = N3.frac (1675366472413) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1675366472413 : Int) * 2199023255552 = (1675366472413 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.lo) = q11EdgeS003G009082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P00.l.hi = N3.frac (1675366472415) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1675366472415 : Int) * 2199023255552 = (1675366472415 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P00LogValue.hi) = q11EdgeS003G009082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P00.a.lo = N3.frac (401730467601) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (401730467601 : Int) * 274877906944 = (401730467601 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G009082P00AtanValue.lo = q11EdgeS003G009082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P00.a.hi = N3.frac (803460935203) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (803460935203 : Int) * 549755813888 = (803460935203 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G009082P00AtanValue.hi = q11EdgeS003G009082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P00_exact : edge (q11EdgeS003G009082X - pinnedEdge 0) q11EdgeS003G009082Y = q11EdgeS003G009082P00 := by
  rw [q11EdgeS003G009082P00U_exact]
  exact q11EdgeS003G009082P00AtU_exact

end Li2Lean.P0.Q11Data
end
