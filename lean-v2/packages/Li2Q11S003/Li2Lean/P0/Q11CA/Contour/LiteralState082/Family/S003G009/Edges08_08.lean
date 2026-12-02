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
def q11EdgeS003G009082P08U : Rat := ((5707524161531169520871 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082P08LogArgument : Rat := ((33970485477238804121420693588364327704598641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082P08AtanArgument : Rat := ((5707524161531169520871 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082P08U_exact : q11EdgeS003G009082X - pinnedEdge 8 = q11EdgeS003G009082P08U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (40 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (5707524161531169520871 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 8) = N3.frac (5707524161531169520871) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P08U = N3.frac (5707524161531169520871) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5707524161531169520871 : Int) * 5053189428987880645000 = (5707524161531169520871 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 8) = q11EdgeS003G009082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P08LogArgument_exact : q11EdgeS003G009082P08U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P08LogArgument := by
  have hBridge1 : q11EdgeS003G009082P08U = N3.frac (5707524161531169520871) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5707524161531169520871 : Int) * (5707524161531169520871 : Int) * (25534723405234863247855550288765616025000000 : Int) = (32575832054462079669198193588364327704598641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082P08U * q11EdgeS003G009082P08U) = N3.frac (32575832054462079669198193588364327704598641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08U ^ 2) = (q11EdgeS003G009082P08U * q11EdgeS003G009082P08U) := pow_two q11EdgeS003G009082P08U
  have hBridge8 : (q11EdgeS003G009082P08U ^ 2) = N3.frac (32575832054462079669198193588364327704598641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32575832054462079669198193588364327704598641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (33970485477238804121420693588364327704598641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P08U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P08LogArgument = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33970485477238804121420693588364327704598641 : Int) * 25534723405234863247855550288765616025000000 = (33970485477238804121420693588364327704598641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082P08U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P08AtanArgument_exact : q11EdgeS003G009082P08U / q11EdgeS003G009082Y = q11EdgeS003G009082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P08U = N3.frac (5707524161531169520871) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5707524161531169520871 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (5707524161531169520871 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P08U / q11EdgeS003G009082Y) = N3.frac (5707524161531169520871) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P08AtanArgument = N3.frac (5707524161531169520871) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5707524161531169520871 : Int) * 1180954454150000000000 = (5707524161531169520871 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P08U / q11EdgeS003G009082Y) = q11EdgeS003G009082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P08LogK : Int := 0
def q11EdgeS003G009082P08LogDown : Rat := ((1462751062177 : Rat) / 1099511627776)
def q11EdgeS003G009082P08LogUp : Rat := ((731375531089 : Rat) / 549755813888)
def q11EdgeS003G009082P08LogY : Rat := ((363239434401 : Rat) / 2562262689953)
theorem q11EdgeS003G009082P08LogK_exact : logRed q11EdgeS003G009082P08LogArgument = q11EdgeS003G009082P08LogK := by
  have hBridge1 : q11EdgeS003G009082P08LogArgument = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5613994765511098024725785613239496320533039 : Int) * 33970485477238804121420693588364327704598641 + (7468658446951965628269706678383321719688027 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P08LogArgument.num = (33970485477238804121420693588364327704598641 : Int) ∧ q11EdgeS003G009082P08LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-5613994765511098024725785613239496320533039) (7468658446951965628269706678383321719688027) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33970485477238804121420693588364327704598641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33970485477238804121420693588364327704598641 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33970485477238804121420693588364327704598641 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33970485477238804121420693588364327704598641 : Int) * 1 * (25534723405234863247855550288765616025000000 : Int) = (33970485477238804121420693588364327704598641 : Int) * 25534723405234863247855550288765616025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P08LogArgument / pow2z (0 : Int)) = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33970485477238804121420693588364327704598641 : Int) * 3 ≤ (4 : Int) * 25534723405234863247855550288765616025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227437189223040627160120389969480986204077 rfl
  have hBridge42 : (q11EdgeS003G009082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt45 : (2 : Int) * 25534723405234863247855550288765616025000000 ≤ (33970485477238804121420693588364327704598641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50842009621246685868550980187561751063795923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33970485477238804121420693588364327704598641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G009082P08LogDown_exact : rdn (q11EdgeS003G009082P08LogArgument / pow2z q11EdgeS003G009082P08LogK) = q11EdgeS003G009082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogArgument = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33970485477238804121420693588364327704598641 : Int) * 1 * (25534723405234863247855550288765616025000000 : Int) = (33970485477238804121420693588364327704598641 : Int) * 25534723405234863247855550288765616025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P08LogArgument / pow2z q11EdgeS003G009082P08LogK) = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25534723405234863247855550288765616025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1462751062177 : Int) * 25534723405234863247855550288765616025000000 ≤ (33970485477238804121420693588364327704598641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16607099462838154676644537050662860242452416 rfl
  have hInt18 : (33970485477238804121420693588364327704598641 : Int) * 1099511627776 < ((1462751062177 : Int)+1) * 25534723405234863247855550288765616025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8927623942396708571211013238102755782547583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P08LogArgument / pow2z q11EdgeS003G009082P08LogK)) = N3.frac (1462751062177) 1099511627776 := root129_rdn_cert (1462751062177 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P08LogDown = N3.frac (1462751062177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1462751062177 : Int) * 1099511627776 = (1462751062177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P08LogArgument / pow2z q11EdgeS003G009082P08LogK)) = q11EdgeS003G009082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P08LogUp_exact : rup (q11EdgeS003G009082P08LogArgument / pow2z q11EdgeS003G009082P08LogK) = q11EdgeS003G009082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogArgument = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33970485477238804121420693588364327704598641 : Int) * 1 * (25534723405234863247855550288765616025000000 : Int) = (33970485477238804121420693588364327704598641 : Int) * 25534723405234863247855550288765616025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P08LogArgument / pow2z q11EdgeS003G009082P08LogK) = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25534723405234863247855550288765616025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1462751062178 : Int)-1) * 25534723405234863247855550288765616025000000 < (33970485477238804121420693588364327704598641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16607099462838154676644537050662860242452415 rfl
  have hInt18 : (33970485477238804121420693588364327704598641 : Int) * 1099511627776 ≤ (1462751062178 : Int) * 25534723405234863247855550288765616025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8927623942396708571211013238102755782547584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P08LogArgument / pow2z q11EdgeS003G009082P08LogK)) = N3.frac (1462751062178) 1099511627776 := root129_rup_cert (1462751062178 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P08LogUp = N3.frac (731375531089) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1462751062178 : Int) * 549755813888 = (731375531089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P08LogArgument / pow2z q11EdgeS003G009082P08LogK)) = q11EdgeS003G009082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P08LogY_exact : logCoordinate q11EdgeS003G009082P08LogDown = q11EdgeS003G009082P08LogY := by
  have hBridge1 : q11EdgeS003G009082P08LogDown = N3.frac (1462751062177) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1462751062177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (363239434401 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P08LogDown - (1 : Rat)) = N3.frac (363239434401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1462751062177 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2562262689953 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P08LogDown + (1 : Rat)) = N3.frac (2562262689953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363239434401 : Int) * 1099511627776 * (2562262689953 : Int) = (363239434401 : Int) * 1099511627776 * (2562262689953 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P08LogDown - (1 : Rat)) / (q11EdgeS003G009082P08LogDown + (1 : Rat))) = N3.frac (363239434401) (2562262689953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P08LogDown = ((q11EdgeS003G009082P08LogDown - (1 : Rat)) / (q11EdgeS003G009082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P08LogDown = N3.frac (363239434401) (2562262689953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt23 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (363239434401 : Int) * 2562262689953 = (363239434401 : Int) * 2562262689953 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P08LogDown = q11EdgeS003G009082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P08LogH0 : Rat := ((4727508292035777819207905921851561938807175545659948853792348061063959345312522597192364911571832361285381482677911176107641868 : Rat) / 4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865)
def q11EdgeS003G009082P08LogH1 : Rat := ((723987358059063432325070434943629092561143524259619802028975758877062184453513183793476053769655419809 : Rat) / 2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955)
def q11EdgeS003G009082P08LogH2 : Rat := ((22106519025097717432556033098612830029350474880116199585332228110804630490208 : Rat) / 108943831662962090517749366722146256374328376702420784867076333384144300601665)
def q11EdgeS003G009082P08LogH3 : Rat := ((481651872932330679308594327418960789718093202593975 : Rat) / 3318832513024085767664678521633764518071970903775437)
def q11EdgeS003G009082P08LogH4 : Rat := ((73404576995912642918623508 : Rat) / 649953819140193157307078691)
def q11EdgeS003G009082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P08LogP1 : Rat := ((131942886703958382228801 : Rat) / 6565190092325183407142209)
def q11EdgeS003G009082P08LogP2 : Rat := ((17408925351773597645875636429562687572313897601 : Rat) / 43101720948364750229411409371867071663272349399681)
def q11EdgeS003G009082P08LogP3 : Rat := ((2296983865326732618976139626124009625356627349082388316546633667006401 : Rat) / 282970991332369066279868484992587678894359420006287752901496969828946235329)
def q11EdgeS003G009082P08LogP4 : Rat := ((303070681903625480539115028581450321628034661479736854186053357718859121400025161247913555201 : Rat) / 1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761)
def q11EdgeS003G009082P08LogP5 : Rat := ((39988020645701466699323421061528358306142693024784812235878301207225969745002152533801049058557734199847514125544001 : Rat) / 12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049)
def q11EdgeS003G009082P08LogP6 : Rat := ((5276134877571337333021525286690972433204662068109398407023852432565159593432899646109099950451714754999921420207830645126296893204974972801 : Rat) / 80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241)
theorem q11EdgeS003G009082P08LogH6_exact : hsum (q11EdgeS003G009082P08LogY ^ 2) 6 0 = q11EdgeS003G009082P08LogH6 := by
  have hBridge1 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt2 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge6 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge8 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P08LogH5_exact : hsum (q11EdgeS003G009082P08LogY ^ 2) 5 1 = q11EdgeS003G009082P08LogH5 := by
  have hBridge1 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt2 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge6 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge8 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131942886703958382228801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6565190092325183407142209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH6)) = q11EdgeS003G009082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 5 0 q11EdgeS003G009082P08LogH6 q11EdgeS003G009082P08LogH5 q11EdgeS003G009082P08LogH6_exact hBridge32
theorem q11EdgeS003G009082P08LogH4_exact : hsum (q11EdgeS003G009082P08LogY ^ 2) 4 2 = q11EdgeS003G009082P08LogH4 := by
  have hBridge1 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt2 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge6 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge8 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogH4 = N3.frac (73404576995912642918623508) (649953819140193157307078691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72217091015577017478564299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131942886703958382228801 : Int) * (1 : Int) * (72217091015577017478564299 : Int) = (131942886703958382228801 : Int) * 6565190092325183407142209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH5) = N3.frac (131942886703958382228801) (72217091015577017478564299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72217091015577017478564299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649953819140193157307078691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72217091015577017478564299 + (131942886703958382228801 : Int) * 9) * (649953819140193157307078691 : Int) = (73404576995912642918623508 : Int) * 9 * 72217091015577017478564299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH5)) = N3.frac (73404576995912642918623508) (649953819140193157307078691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649953819140193157307078691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649953819140193157307078691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73404576995912642918623508 : Int) * 649953819140193157307078691 = (73404576995912642918623508 : Int) * 649953819140193157307078691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH5)) = q11EdgeS003G009082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 4 1 q11EdgeS003G009082P08LogH5 q11EdgeS003G009082P08LogH4 q11EdgeS003G009082P08LogH5_exact hBridge32
theorem q11EdgeS003G009082P08LogH3_exact : hsum (q11EdgeS003G009082P08LogY ^ 2) 3 3 = q11EdgeS003G009082P08LogH3 := by
  have hBridge1 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt2 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge6 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge8 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogH3 = N3.frac (481651872932330679308594327418960789718093202593975) (3318832513024085767664678521633764518071970903775437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P08LogH4 = N3.frac (73404576995912642918623508) (649953819140193157307078691) := rfl
  have hInt19 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649953819140193157307078691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (474118930432012252523525503090537788295995843396491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131942886703958382228801 : Int) * (73404576995912642918623508 : Int) * (474118930432012252523525503090537788295995843396491 : Int) = (1076134642902632397866974904060428774585337028212 : Int) * 6565190092325183407142209 * 649953819140193157307078691 := rfl
  have hBridge23 : ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH4) = N3.frac (1076134642902632397866974904060428774585337028212) (474118930432012252523525503090537788295995843396491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (474118930432012252523525503090537788295995843396491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3318832513024085767664678521633764518071970903775437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 474118930432012252523525503090537788295995843396491 + (1076134642902632397866974904060428774585337028212 : Int) * 7) * (3318832513024085767664678521633764518071970903775437 : Int) = (481651872932330679308594327418960789718093202593975 : Int) * 7 * 474118930432012252523525503090537788295995843396491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH4)) = N3.frac (481651872932330679308594327418960789718093202593975) (3318832513024085767664678521633764518071970903775437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3318832513024085767664678521633764518071970903775437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3318832513024085767664678521633764518071970903775437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (481651872932330679308594327418960789718093202593975 : Int) * 3318832513024085767664678521633764518071970903775437 = (481651872932330679308594327418960789718093202593975 : Int) * 3318832513024085767664678521633764518071970903775437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH4)) = q11EdgeS003G009082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 3 2 q11EdgeS003G009082P08LogH4 q11EdgeS003G009082P08LogH3 q11EdgeS003G009082P08LogH4_exact hBridge32
theorem q11EdgeS003G009082P08LogH2_exact : hsum (q11EdgeS003G009082P08LogY ^ 2) 2 4 = q11EdgeS003G009082P08LogH2 := by
  have hBridge1 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt2 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge6 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge8 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogH2 = N3.frac (22106519025097717432556033098612830029350474880116199585332228110804630490208) (108943831662962090517749366722146256374328376702420784867076333384144300601665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P08LogH3 = N3.frac (481651872932330679308594327418960789718093202593975) (3318832513024085767664678521633764518071970903775437) := rfl
  have hInt19 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3318832513024085767664678521633764518071970903775437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21788766332592418103549873344429251274865675340484156973415266676828860120333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131942886703958382228801 : Int) * (481651872932330679308594327418960789718093202593975 : Int) * (21788766332592418103549873344429251274865675340484156973415266676828860120333 : Int) = (63550538501059865801231950836715750896959907926408522383392286795154073975 : Int) * 6565190092325183407142209 * 3318832513024085767664678521633764518071970903775437 := rfl
  have hBridge23 : ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH3) = N3.frac (63550538501059865801231950836715750896959907926408522383392286795154073975) (21788766332592418103549873344429251274865675340484156973415266676828860120333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21788766332592418103549873344429251274865675340484156973415266676828860120333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108943831662962090517749366722146256374328376702420784867076333384144300601665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21788766332592418103549873344429251274865675340484156973415266676828860120333 + (63550538501059865801231950836715750896959907926408522383392286795154073975 : Int) * 5) * (108943831662962090517749366722146256374328376702420784867076333384144300601665 : Int) = (22106519025097717432556033098612830029350474880116199585332228110804630490208 : Int) * 5 * 21788766332592418103549873344429251274865675340484156973415266676828860120333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH3)) = N3.frac (22106519025097717432556033098612830029350474880116199585332228110804630490208) (108943831662962090517749366722146256374328376702420784867076333384144300601665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108943831662962090517749366722146256374328376702420784867076333384144300601665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108943831662962090517749366722146256374328376702420784867076333384144300601665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22106519025097717432556033098612830029350474880116199585332228110804630490208 : Int) * 108943831662962090517749366722146256374328376702420784867076333384144300601665 = (22106519025097717432556033098612830029350474880116199585332228110804630490208 : Int) * 108943831662962090517749366722146256374328376702420784867076333384144300601665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH3)) = q11EdgeS003G009082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 2 3 q11EdgeS003G009082P08LogH3 q11EdgeS003G009082P08LogH2 q11EdgeS003G009082P08LogH3_exact hBridge32
theorem q11EdgeS003G009082P08LogH1_exact : hsum (q11EdgeS003G009082P08LogY ^ 2) 1 5 = q11EdgeS003G009082P08LogH1 := by
  have hBridge1 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt2 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge6 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge8 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogH1 = N3.frac (723987358059063432325070434943629092561143524259619802028975758877062184453513183793476053769655419809) (2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P08LogH2 = N3.frac (22106519025097717432556033098612830029350474880116199585332228110804630490208) (108943831662962090517749366722146256374328376702420784867076333384144300601665) := rfl
  have hInt19 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108943831662962090517749366722146256374328376702420784867076333384144300601665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (715236964253621326406024574206871428296871063573465835069802561034437473822406638446687351416917177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131942886703958382228801 : Int) * (22106519025097717432556033098612830029350474880116199585332228110804630490208 : Int) * (715236964253621326406024574206871428296871063573465835069802561034437473822406638446687351416917177985 : Int) = (2916797935147368639681953578919221421424153562051322319724399280874903543702181782262900784246080608 : Int) * 6565190092325183407142209 * 108943831662962090517749366722146256374328376702420784867076333384144300601665 := rfl
  have hBridge23 : ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH2) = N3.frac (2916797935147368639681953578919221421424153562051322319724399280874903543702181782262900784246080608) (715236964253621326406024574206871428296871063573465835069802561034437473822406638446687351416917177985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (715236964253621326406024574206871428296871063573465835069802561034437473822406638446687351416917177985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 715236964253621326406024574206871428296871063573465835069802561034437473822406638446687351416917177985 + (2916797935147368639681953578919221421424153562051322319724399280874903543702181782262900784246080608 : Int) * 3) * (2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955 : Int) = (723987358059063432325070434943629092561143524259619802028975758877062184453513183793476053769655419809 : Int) * 3 * 715236964253621326406024574206871428296871063573465835069802561034437473822406638446687351416917177985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH2)) = N3.frac (723987358059063432325070434943629092561143524259619802028975758877062184453513183793476053769655419809) (2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (723987358059063432325070434943629092561143524259619802028975758877062184453513183793476053769655419809 : Int) * 2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955 = (723987358059063432325070434943629092561143524259619802028975758877062184453513183793476053769655419809 : Int) * 2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH2)) = q11EdgeS003G009082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 1 4 q11EdgeS003G009082P08LogH2 q11EdgeS003G009082P08LogH1 q11EdgeS003G009082P08LogH2_exact hBridge32
theorem q11EdgeS003G009082P08LogH0_exact : hsum (q11EdgeS003G009082P08LogY ^ 2) 0 6 = q11EdgeS003G009082P08LogH0 := by
  have hBridge1 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt2 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge6 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge8 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P08LogH0 = N3.frac (4727508292035777819207905921851561938807175545659948853792348061063959345312522597192364911571832361285381482677911176107641868) (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P08LogH1 = N3.frac (723987358059063432325070434943629092561143524259619802028975758877062184453513183793476053769655419809) (2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955) := rfl
  have hInt19 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131942886703958382228801 : Int) * (723987358059063432325070434943629092561143524259619802028975758877062184453513183793476053769655419809 : Int) * (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 : Int) = (31841660653161719017132489701977507861480081948011120452371206838627688826203792398957019483443936749234591126275106248573003 : Int) * 6565190092325183407142209 * 2145710892760863979218073722620614284890613190720397505209407683103312421467219915340062054250751533955 := rfl
  have hBridge23 : ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH1) = N3.frac (31841660653161719017132489701977507861480081948011120452371206838627688826203792398957019483443936749234591126275106248573003) (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 + (31841660653161719017132489701977507861480081948011120452371206838627688826203792398957019483443936749234591126275106248573003 : Int) * 1) * (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 : Int) = (4727508292035777819207905921851561938807175545659948853792348061063959345312522597192364911571832361285381482677911176107641868 : Int) * 1 * 4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH1)) = N3.frac (4727508292035777819207905921851561938807175545659948853792348061063959345312522597192364911571832361285381482677911176107641868) (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4727508292035777819207905921851561938807175545659948853792348061063959345312522597192364911571832361285381482677911176107641868 : Int) * 4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 = (4727508292035777819207905921851561938807175545659948853792348061063959345312522597192364911571832361285381482677911176107641868 : Int) * 4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P08LogY ^ 2) * q11EdgeS003G009082P08LogH1)) = q11EdgeS003G009082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 0 5 q11EdgeS003G009082P08LogH1 q11EdgeS003G009082P08LogH0 q11EdgeS003G009082P08LogH1_exact hBridge32
theorem q11EdgeS003G009082P08LogP0_exact : (q11EdgeS003G009082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P08LogP0 := by
  have hBridge1 : q11EdgeS003G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P08LogP1_exact : (q11EdgeS003G009082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P08LogP1 := by
  have hBridge1 : q11EdgeS003G009082P08LogP1 = N3.frac (131942886703958382228801) (6565190092325183407142209) := rfl
  have hBridge2 : q11EdgeS003G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt4 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge8 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge10 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (131942886703958382228801 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 1 * 6565190092325183407142209 := rfl
  have hBridge15 : (q11EdgeS003G009082P08LogP0 * (q11EdgeS003G009082P08LogY ^ 2)) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131942886703958382228801 : Int) * 6565190092325183407142209 = (131942886703958382228801 : Int) * 6565190092325183407142209 := rfl
  have hBridge19 : (q11EdgeS003G009082P08LogP0 * (q11EdgeS003G009082P08LogY ^ 2)) = q11EdgeS003G009082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 0 q11EdgeS003G009082P08LogP0 q11EdgeS003G009082P08LogP1 q11EdgeS003G009082P08LogP0_exact hBridge19
theorem q11EdgeS003G009082P08LogP2_exact : (q11EdgeS003G009082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P08LogP2 := by
  have hBridge1 : q11EdgeS003G009082P08LogP2 = N3.frac (17408925351773597645875636429562687572313897601) (43101720948364750229411409371867071663272349399681) := rfl
  have hBridge2 : q11EdgeS003G009082P08LogP1 = N3.frac (131942886703958382228801) (6565190092325183407142209) := rfl
  have hBridge3 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt4 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge8 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge10 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge9.trans hBridge8
  have hInt11 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43101720948364750229411409371867071663272349399681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131942886703958382228801 : Int) * (131942886703958382228801 : Int) * (43101720948364750229411409371867071663272349399681 : Int) = (17408925351773597645875636429562687572313897601 : Int) * 6565190092325183407142209 * 6565190092325183407142209 := rfl
  have hBridge15 : (q11EdgeS003G009082P08LogP1 * (q11EdgeS003G009082P08LogY ^ 2)) = N3.frac (17408925351773597645875636429562687572313897601) (43101720948364750229411409371867071663272349399681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43101720948364750229411409371867071663272349399681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43101720948364750229411409371867071663272349399681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17408925351773597645875636429562687572313897601 : Int) * 43101720948364750229411409371867071663272349399681 = (17408925351773597645875636429562687572313897601 : Int) * 43101720948364750229411409371867071663272349399681 := rfl
  have hBridge19 : (q11EdgeS003G009082P08LogP1 * (q11EdgeS003G009082P08LogY ^ 2)) = q11EdgeS003G009082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 1 q11EdgeS003G009082P08LogP1 q11EdgeS003G009082P08LogP2 q11EdgeS003G009082P08LogP1_exact hBridge19
theorem q11EdgeS003G009082P08LogP3_exact : (q11EdgeS003G009082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P08LogP3 := by
  have hBridge1 : q11EdgeS003G009082P08LogP3 = N3.frac (2296983865326732618976139626124009625356627349082388316546633667006401) (282970991332369066279868484992587678894359420006287752901496969828946235329) := rfl
  have hBridge2 : q11EdgeS003G009082P08LogP2 = N3.frac (17408925351773597645875636429562687572313897601) (43101720948364750229411409371867071663272349399681) := rfl
  have hBridge3 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt4 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge8 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge10 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge9.trans hBridge8
  have hInt11 : (43101720948364750229411409371867071663272349399681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (282970991332369066279868484992587678894359420006287752901496969828946235329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17408925351773597645875636429562687572313897601 : Int) * (131942886703958382228801 : Int) * (282970991332369066279868484992587678894359420006287752901496969828946235329 : Int) = (2296983865326732618976139626124009625356627349082388316546633667006401 : Int) * 43101720948364750229411409371867071663272349399681 * 6565190092325183407142209 := rfl
  have hBridge15 : (q11EdgeS003G009082P08LogP2 * (q11EdgeS003G009082P08LogY ^ 2)) = N3.frac (2296983865326732618976139626124009625356627349082388316546633667006401) (282970991332369066279868484992587678894359420006287752901496969828946235329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (282970991332369066279868484992587678894359420006287752901496969828946235329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282970991332369066279868484992587678894359420006287752901496969828946235329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2296983865326732618976139626124009625356627349082388316546633667006401 : Int) * 282970991332369066279868484992587678894359420006287752901496969828946235329 = (2296983865326732618976139626124009625356627349082388316546633667006401 : Int) * 282970991332369066279868484992587678894359420006287752901496969828946235329 := rfl
  have hBridge19 : (q11EdgeS003G009082P08LogP2 * (q11EdgeS003G009082P08LogY ^ 2)) = q11EdgeS003G009082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 2 q11EdgeS003G009082P08LogP2 q11EdgeS003G009082P08LogP3 q11EdgeS003G009082P08LogP2_exact hBridge19
theorem q11EdgeS003G009082P08LogP4_exact : (q11EdgeS003G009082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P08LogP4 := by
  have hBridge1 : q11EdgeS003G009082P08LogP4 = N3.frac (303070681903625480539115028581450321628034661479736854186053357718859121400025161247913555201) (1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761) := rfl
  have hBridge2 : q11EdgeS003G009082P08LogP3 = N3.frac (2296983865326732618976139626124009625356627349082388316546633667006401) (282970991332369066279868484992587678894359420006287752901496969828946235329) := rfl
  have hBridge3 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt4 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge8 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge10 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge9.trans hBridge8
  have hInt11 : (282970991332369066279868484992587678894359420006287752901496969828946235329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2296983865326732618976139626124009625356627349082388316546633667006401 : Int) * (131942886703958382228801 : Int) * (1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761 : Int) = (303070681903625480539115028581450321628034661479736854186053357718859121400025161247913555201 : Int) * 282970991332369066279868484992587678894359420006287752901496969828946235329 * 6565190092325183407142209 := rfl
  have hBridge15 : (q11EdgeS003G009082P08LogP3 * (q11EdgeS003G009082P08LogY ^ 2)) = N3.frac (303070681903625480539115028581450321628034661479736854186053357718859121400025161247913555201) (1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (303070681903625480539115028581450321628034661479736854186053357718859121400025161247913555201 : Int) * 1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761 = (303070681903625480539115028581450321628034661479736854186053357718859121400025161247913555201 : Int) * 1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761 := rfl
  have hBridge19 : (q11EdgeS003G009082P08LogP3 * (q11EdgeS003G009082P08LogY ^ 2)) = q11EdgeS003G009082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 3 q11EdgeS003G009082P08LogP3 q11EdgeS003G009082P08LogP4 q11EdgeS003G009082P08LogP3_exact hBridge19
theorem q11EdgeS003G009082P08LogP5_exact : (q11EdgeS003G009082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P08LogP5 := by
  have hBridge1 : q11EdgeS003G009082P08LogP5 = N3.frac (39988020645701466699323421061528358306142693024784812235878301207225969745002152533801049058557734199847514125544001) (12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049) := rfl
  have hBridge2 : q11EdgeS003G009082P08LogP4 = N3.frac (303070681903625480539115028581450321628034661479736854186053357718859121400025161247913555201) (1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761) := rfl
  have hBridge3 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt4 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge8 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge10 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge9.trans hBridge8
  have hInt11 : (1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (303070681903625480539115028581450321628034661479736854186053357718859121400025161247913555201 : Int) * (131942886703958382228801 : Int) * (12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049 : Int) = (39988020645701466699323421061528358306142693024784812235878301207225969745002152533801049058557734199847514125544001 : Int) * 1857758348710704743911752140797068644926937827463547623557928729959577854084173086874512601082901761 * 6565190092325183407142209 := rfl
  have hBridge15 : (q11EdgeS003G009082P08LogP4 * (q11EdgeS003G009082P08LogY ^ 2)) = N3.frac (39988020645701466699323421061528358306142693024784812235878301207225969745002152533801049058557734199847514125544001) (12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39988020645701466699323421061528358306142693024784812235878301207225969745002152533801049058557734199847514125544001 : Int) * 12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049 = (39988020645701466699323421061528358306142693024784812235878301207225969745002152533801049058557734199847514125544001 : Int) * 12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049 := rfl
  have hBridge19 : (q11EdgeS003G009082P08LogP4 * (q11EdgeS003G009082P08LogY ^ 2)) = q11EdgeS003G009082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 4 q11EdgeS003G009082P08LogP4 q11EdgeS003G009082P08LogP5 q11EdgeS003G009082P08LogP4_exact hBridge19
theorem q11EdgeS003G009082P08LogP6_exact : (q11EdgeS003G009082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P08LogP6 := by
  have hBridge1 : q11EdgeS003G009082P08LogP6 = N3.frac (5276134877571337333021525286690972433204662068109398407023852432565159593432899646109099950451714754999921420207830645126296893204974972801) (80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241) := rfl
  have hBridge2 : q11EdgeS003G009082P08LogP5 = N3.frac (39988020645701466699323421061528358306142693024784812235878301207225969745002152533801049058557734199847514125544001) (12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049) := rfl
  have hBridge3 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hInt4 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge8 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge10 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge9.trans hBridge8
  have hInt11 : (12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39988020645701466699323421061528358306142693024784812235878301207225969745002152533801049058557734199847514125544001 : Int) * (131942886703958382228801 : Int) * (80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241 : Int) = (5276134877571337333021525286690972433204662068109398407023852432565159593432899646109099950451714754999921420207830645126296893204974972801 : Int) * 12196536704889911948547463460128790729729079126524513593090848972013848458406022869593267252177632271522459458575678103530049 * 6565190092325183407142209 := rfl
  have hBridge15 : (q11EdgeS003G009082P08LogP5 * (q11EdgeS003G009082P08LogY ^ 2)) = N3.frac (5276134877571337333021525286690972433204662068109398407023852432565159593432899646109099950451714754999921420207830645126296893204974972801) (80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5276134877571337333021525286690972433204662068109398407023852432565159593432899646109099950451714754999921420207830645126296893204974972801 : Int) * 80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241 = (5276134877571337333021525286690972433204662068109398407023852432565159593432899646109099950451714754999921420207830645126296893204974972801 : Int) * 80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241 := rfl
  have hBridge19 : (q11EdgeS003G009082P08LogP5 * (q11EdgeS003G009082P08LogY ^ 2)) = q11EdgeS003G009082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08LogY ^ 2) 5 q11EdgeS003G009082P08LogP5 q11EdgeS003G009082P08LogP6 q11EdgeS003G009082P08LogP5_exact hBridge19
def q11EdgeS003G009082P08LogPositive : QI := ⟨((19616170165 : Rat) / 68719476736), ((78464680671 : Rat) / 274877906944)⟩
theorem q11EdgeS003G009082P08LogPositive_exact : logPos q11EdgeS003G009082P08LogArgument q11EdgeS003G009082P08LogK = q11EdgeS003G009082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P08LogArgument q11EdgeS003G009082P08LogK q11EdgeS003G009082P08LogDown q11EdgeS003G009082P08LogUp q11EdgeS003G009082P08LogY q11EdgeS003G009082P08LogH0 q11EdgeS003G009082P08LogP6 q11EdgeS003G009082P08LogPositive
    q11EdgeS003G009082P08LogDown_exact q11EdgeS003G009082P08LogUp_exact q11EdgeS003G009082P08LogY_exact q11EdgeS003G009082P08LogH0_exact q11EdgeS003G009082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P08LogDown = N3.frac (1462751062177) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P08LogUp = N3.frac (731375531089) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082P08LogY = N3.frac (363239434401) (2562262689953) := rfl
  have hBridge7 : q11EdgeS003G009082P08LogH0 = N3.frac (4727508292035777819207905921851561938807175545659948853792348061063959345312522597192364911571832361285381482677911176107641868) (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865) := rfl
  have hBridge8 : q11EdgeS003G009082P08LogP6 = N3.frac (5276134877571337333021525286690972433204662068109398407023852432565159593432899646109099950451714754999921420207830645126296893204974972801) (80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1462751062177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1462751062176 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2562262689953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562262689952 rfl
  have hInt15 : (0 : Int) * 2562262689953 ≤ (363239434401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 363239434401 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G009082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363239434401 : Int) * (4727508292035777819207905921851561938807175545659948853792348061063959345312522597192364911571832361285381482677911176107641868 : Int) * (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 : Int) = (1717217438125113467905180980880979865330737417805838371930120753602601602876978958786686181074950766796490259117443234465456536826187101068 : Int) * 2562262689953 * 4695666631382616100190773432149584430945695463711937733339976854225331656486318804793407892088388424536146891551636069859068865 := rfl
  have hBridge21 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0) = N3.frac (1717217438125113467905180980880979865330737417805838371930120753602601602876978958786686181074950766796490259117443234465456536826187101068) (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1717217438125113467905180980880979865330737417805838371930120753602601602876978958786686181074950766796490259117443234465456536826187101068 : Int) * (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 : Int) = (3434434876250226935810361961761959730661474835611676743860241507205203205753957917573372362149901533592980518234886468930913073652374202136 : Int) * 1 * 12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) = N3.frac (3434434876250226935810361961761959730661474835611676743860241507205203205753957917573372362149901533592980518234886468930913073652374202136) (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (205166989181853149459575541149542586044454371860448868532651721663144891560507991661140517030477028786660634102639043734014132218591930803784688890154073684592673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363239434401 : Int) * (5276134877571337333021525286690972433204662068109398407023852432565159593432899646109099950451714754999921420207830645126296893204974972801 : Int) * (205166989181853149459575541149542586044454371860448868532651721663144891560507991661140517030477028786660634102639043734014132218591930803784688890154073684592673 : Int) = (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201 : Int) * 2562262689953 * 80072581935623689236387333315793936300222475185227524374699229339656721668718462890926411915380374268605344166824477668936779729260296668121847738241 := rfl
  have hBridge31 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) = N3.frac (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201) (205166989181853149459575541149542586044454371860448868532651721663144891560507991661140517030477028786660634102639043734014132218591930803784688890154073684592673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2562262689953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (363239434401 : Int) * (363239434401 : Int) * (6565190092325183407142209 : Int) = (131942886703958382228801 : Int) * 2562262689953 * 2562262689953 := rfl
  have hBridge36 : (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) = N3.frac (131942886703958382228801) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G009082P08LogY ^ 2) = (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogY) := pow_two q11EdgeS003G009082P08LogY
  have hBridge38 : (q11EdgeS003G009082P08LogY ^ 2) = N3.frac (131942886703958382228801) (6565190092325183407142209) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6565190092325183407142209 - (131942886703958382228801 : Int) * 1) * (6565190092325183407142209 : Int) = (6433247205621225024913408 : Int) * 1 * 6565190092325183407142209 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2)) = N3.frac (6433247205621225024913408) (6565190092325183407142209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (205166989181853149459575541149542586044454371860448868532651721663144891560507991661140517030477028786660634102639043734014132218591930803784688890154073684592673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6565190092325183407142209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (201043677529284373751503399379808636397322498685992993181835249075756659971761745899172217723390511097439417759235830577722147568140614315306189715129942331621376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6433247205621225024913408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201 : Int) * 6565190092325183407142209 * (201043677529284373751503399379808636397322498685992993181835249075756659971761745899172217723390511097439417759235830577722147568140614315306189715129942331621376 : Int) = (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201 : Int) * 205166989181853149459575541149542586044454371860448868532651721663144891560507991661140517030477028786660634102639043734014132218591930803784688890154073684592673 * (6433247205621225024913408 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))) = N3.frac (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201) (201043677529284373751503399379808636397322498685992993181835249075756659971761745899172217723390511097439417759235830577722147568140614315306189715129942331621376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (201043677529284373751503399379808636397322498685992993181835249075756659971761745899172217723390511097439417759235830577722147568140614315306189715129942331621376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201 : Int) * (100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688 : Int) = (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201 : Int) * 1 * 201043677529284373751503399379808636397322498685992993181835249075756659971761745899172217723390511097439417759235830577722147568140614315306189715129942331621376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2)))) = N3.frac (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201) (100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G009082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G009082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G009082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((731375531089 : Int) * 1099511627776 - (1462751062177 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G009082P08LogUp - q11EdgeS003G009082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1462751062177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1462751062177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1462751062177 : Int) = (1 : Int) * 1099511627776 * (1462751062177 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G009082P08LogUp - q11EdgeS003G009082P08LogDown) / q11EdgeS003G009082P08LogDown) = N3.frac (1) (1462751062177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3434434876250226935810361961761959730661474835611676743860241507205203205753957917573372362149901533592980518234886468930913073652374202136 : Int) * 100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688 - (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201 : Int) * 12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345) * (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) = (11047284284524572507720200273047097952548768644245136598471235192239545750365860072720300664374706573870927523516592417966947635003788846100931440446148327734347359 : Int) * 12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 * 100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) = N3.frac (11047284284524572507720200273047097952548768644245136598471235192239545750365860072720300664374706573870927523516592417966947635003788846100931440446148327734347359) (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G009082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11047284284524572507720200273047097952548768644245136598471235192239545750365860072720300664374706573870927523516592417966947635003788846100931440446148327734347359 : Int) * 1 + (0 : Int) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880) * (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) = (11047284284524572507720200273047097952548768644245136598471235192239545750365860072720300664374706573870927523516592417966947635003788846100931440446148327734347359 : Int) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) + ((q11EdgeS003G009082P08LogK : Rat) * L2.lo)) = N3.frac (11047284284524572507720200273047097952548768644245136598471235192239545750365860072720300664374706573870927523516592417966947635003788846100931440446148327734347359) (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3434434876250226935810361961761959730661474835611676743860241507205203205753957917573372362149901533592980518234886468930913073652374202136 : Int) * 100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688 + (1916500248752401953375914625495948199509944201496396816759714543321056564296865581398062526341257992066757743475737055406871030699378609279595598727201 : Int) * 12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345) * (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) = (11047284286000277699259549777146552214180648757867793633623460741144525948723073627228887162051214719153696177407995880443265167667079539739452969591436938754292129 : Int) * 12031531414048964016437137690731160335106006434516899274945730705578157244142200581112685216024333671488695480629034406355198815646770613345 * 100521838764642186875751699689904318198661249342996496590917624537878329985880872949586108861695255548719708879617915288861073784070307157653094857564971165810688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) = N3.frac (11047284286000277699259549777146552214180648757867793633623460741144525948723073627228887162051214719153696177407995880443265167667079539739452969591436938754292129) (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1462751062177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11047284286000277699259549777146552214180648757867793633623460741144525948723073627228887162051214719153696177407995880443265167667079539739452969591436938754292129 : Int) * 1462751062177 + (1 : Int) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880) * (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) = (11047284286026735316638947888067910710345276877403108935168121552892477577807377596578281716454722522440002588036724484461443576260156968717516745782070224470833569 : Int) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 * 1462751062177 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) + ((q11EdgeS003G009082P08LogUp - q11EdgeS003G009082P08LogDown) / q11EdgeS003G009082P08LogDown)) = N3.frac (11047284286026735316638947888067910710345276877403108935168121552892477577807377596578281716454722522440002588036724484461443576260156968717516745782070224470833569) (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G009082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11047284286026735316638947888067910710345276877403108935168121552892477577807377596578281716454722522440002588036724484461443576260156968717516745782070224470833569 : Int) * 1 + (0 : Int) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880) * (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Int) = (11047284286026735316638947888067910710345276877403108935168121552892477577807377596578281716454722522440002588036724484461443576260156968717516745782070224470833569 : Int) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) + ((q11EdgeS003G009082P08LogUp - q11EdgeS003G009082P08LogDown) / q11EdgeS003G009082P08LogDown)) + ((q11EdgeS003G009082P08LogK : Rat) * L2.hi)) = N3.frac (11047284286026735316638947888067910710345276877403108935168121552892477577807377596578281716454722522440002588036724484461443576260156968717516745782070224470833569) (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (313858722640 : Int) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 ≤ (11047284284524572507720200273047097952548768644245136598471235192239545750365860072720300664374706573870927523516592417966947635003788846100931440446148327734347359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25402781984329399999066765063822111467522230898679218107818247038172848716331796899199805623418565910074446052237995988636743089249839763054533996469533139359760384 rfl
  have hInt114 : (11047284284524572507720200273047097952548768644245136598471235192239545750365860072720300664374706573870927523516592417966947635003788846100931440446148327734347359 : Int) * 1099511627776 < ((313858722640 : Int)+1) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13298125940057841948097639316791051038962350098374433079685038408910308328232339186390846288334107476182641866414901397574770317617228492641907523692980759477354495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) + ((q11EdgeS003G009082P08LogK : Rat) * L2.lo))) = N3.frac (313858722640) 1099511627776 := root129_rdn_cert (313858722640 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((313858722684 : Int)-1) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 < (11047284286026735316638947888067910710345276877403108935168121552892477577807377596578281716454722522440002588036724484461443576260156968717516745782070224470833569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12909216454498636985849000140802526097193148898544078557574644590578373900791607240265139629278032466282298304021310896956255618004774172769011795816770377040789503 rfl
  have hInt118 : (11047284286026735316638947888067910710345276877403108935168121552892477577807377596578281716454722522440002588036724484461443576260156968717516745782070224470833569 : Int) * 1099511627776 ≤ (313858722684 : Int) * 38700907924387241947164404380613162506484580997053651187503285447083157044564136085590651911752673386257087918652897386211513406867068255696441520162513898837114880 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25791691469888604961315404239810636409291432098509572629928640856504783143772528845325512282474640919974789614631586489255257788862294082927429724345743521796325376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) + ((q11EdgeS003G009082P08LogUp - q11EdgeS003G009082P08LogDown) / q11EdgeS003G009082P08LogDown)) + ((q11EdgeS003G009082P08LogK : Rat) * L2.hi))) = N3.frac (313858722684) 1099511627776 := root129_rup_cert (313858722684 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G009082P08LogPositive.lo = N3.frac (19616170165) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G009082P08LogPositive.hi = N3.frac (78464680671) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (313858722640 : Int) * 68719476736 = (19616170165 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) + ((q11EdgeS003G009082P08LogK : Rat) * L2.lo))) = q11EdgeS003G009082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (313858722684 : Int) * 274877906944 = (78464680671 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P08LogY * q11EdgeS003G009082P08LogP6) / ((1 : Rat) - (q11EdgeS003G009082P08LogY ^ 2))))) + ((q11EdgeS003G009082P08LogUp - q11EdgeS003G009082P08LogDown) / q11EdgeS003G009082P08LogDown)) + ((q11EdgeS003G009082P08LogK : Rat) * L2.hi))) = q11EdgeS003G009082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G009082P08LogValue : QI := ⟨((19616170165 : Rat) / 68719476736), ((78464680671 : Rat) / 274877906944)⟩
theorem q11EdgeS003G009082P08LogValue_exact : logI q11EdgeS003G009082P08LogArgument = q11EdgeS003G009082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P08LogArgument q11EdgeS003G009082P08LogK q11EdgeS003G009082P08LogPositive q11EdgeS003G009082P08LogValue q11EdgeS003G009082P08LogK_exact q11EdgeS003G009082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P08LogArgument = N3.frac (33970485477238804121420693588364327704598641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (33970485477238804121420693588364327704598641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33970485477238804121420693588364327704598640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P08LogPositive.lo = N3.frac (19616170165) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G009082P08LogPositive.hi = N3.frac (78464680671) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G009082P08LogValue.lo = N3.frac (19616170165) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G009082P08LogValue.hi = N3.frac (78464680671) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19616170165 : Int) * 68719476736 = (19616170165 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G009082P08LogPositive.lo = q11EdgeS003G009082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78464680671 : Int) * 274877906944 = (78464680671 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G009082P08LogPositive.hi = q11EdgeS003G009082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P08AtanMagnitude : Rat := ((5707524161531169520871 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082P08AtanReduced : Rat := ((1180954454150000000000 : Rat) / 5707524161531169520871)
def q11EdgeS003G009082P08AtanRatio : Rat := ((-983706344931169520871 : Rat) / 24011051100274678083484)
def q11EdgeS003G009082P08AtanDown : Rat := ((-22522890815 : Rat) / 549755813888)
def q11EdgeS003G009082P08AtanUp : Rat := ((-45045781629 : Rat) / 1099511627776)
def q11EdgeS003G009082P08AtanIndex : Nat := 1
theorem q11EdgeS003G009082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P08AtanArgument = q11EdgeS003G009082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P08AtanArgument = N3.frac (5707524161531169520871) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (5707524161531169520871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5707524161531169520871 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P08AtanMagnitude = N3.frac (5707524161531169520871) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5707524161531169520871 : Int) * 1180954454150000000000 = (5707524161531169520871 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082P08AtanArgument = q11EdgeS003G009082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P08AtanMagnitude = q11EdgeS003G009082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P08AtanMagnitude = N3.frac (5707524161531169520871) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (5707524161531169520871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4526569707381169520870 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (5707524161531169520871 : Int) = (1180954454150000000000 : Int) * 1 * (5707524161531169520871 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P08AtanMagnitude) = N3.frac (1180954454150000000000) (5707524161531169520871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P08AtanReduced = N3.frac (1180954454150000000000) (5707524161531169520871) := rfl
  have hInt14 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 5707524161531169520871 = (1180954454150000000000 : Int) * 5707524161531169520871 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P08AtanMagnitude) = q11EdgeS003G009082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P08AtanIndex_exact : atIdx q11EdgeS003G009082P08AtanReduced = q11EdgeS003G009082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P08AtanReduced = N3.frac (1180954454150000000000) (5707524161531169520871) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5707524161531169520871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5707524161531169520870 rfl
  have hInt12 : (1 : Int) * 5707524161531169520871 ≤ (1180954454150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3740111471668830479129 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G009082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5707524161531169520871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5707524161531169520870 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1180954454150000000000 : Int) * 8 < (3 : Int) * 5707524161531169520871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7674936851393508562612 rfl
  have hBridge25 : q11EdgeS003G009082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G009082P08AtanIndex]
theorem q11EdgeS003G009082P08AtanRatio_exact : (q11EdgeS003G009082P08AtanReduced - (q11EdgeS003G009082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P08AtanReduced * ((q11EdgeS003G009082P08AtanIndex : Rat) / 4)) = q11EdgeS003G009082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P08AtanReduced = N3.frac (1180954454150000000000) (5707524161531169520871) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G009082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G009082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22830096646124678083484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 4 - (1 : Int) * 5707524161531169520871) * (22830096646124678083484 : Int) = (-983706344931169520871 : Int) * 5707524161531169520871 * 4 := rfl
  have hBridge16 : (q11EdgeS003G009082P08AtanReduced - ((q11EdgeS003G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-983706344931169520871) (22830096646124678083484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (1 : Int) * (5707524161531169520871 : Int) = (295238613537500000000 : Int) * 5707524161531169520871 * 4 := rfl
  have hBridge22 : (q11EdgeS003G009082P08AtanReduced * ((q11EdgeS003G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (295238613537500000000) (5707524161531169520871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5707524161531169520871 + (295238613537500000000 : Int) * 1) * (5707524161531169520871 : Int) = (6002762775068669520871 : Int) * 1 * 5707524161531169520871 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P08AtanReduced * ((q11EdgeS003G009082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6002762775068669520871) (5707524161531169520871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22830096646124678083484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5707524161531169520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24011051100274678083484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6002762775068669520871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-983706344931169520871 : Int) * 5707524161531169520871 * (24011051100274678083484 : Int) = (-983706344931169520871 : Int) * 22830096646124678083484 * (6002762775068669520871 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P08AtanReduced - ((q11EdgeS003G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P08AtanReduced * ((q11EdgeS003G009082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-983706344931169520871) (24011051100274678083484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P08AtanRatio = N3.frac (-983706344931169520871) (24011051100274678083484) := rfl
  have hInt35 : (24011051100274678083484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24011051100274678083484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-983706344931169520871 : Int) * 24011051100274678083484 = (-983706344931169520871 : Int) * 24011051100274678083484 := rfl
  have hBridge38 : ((q11EdgeS003G009082P08AtanReduced - ((q11EdgeS003G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P08AtanReduced * ((q11EdgeS003G009082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P08AtanDown_exact : rdn q11EdgeS003G009082P08AtanRatio = q11EdgeS003G009082P08AtanDown := by
  have hBridge1 : q11EdgeS003G009082P08AtanRatio = N3.frac (-983706344931169520871) (24011051100274678083484) := rfl
  have hInt2 : 0 < (24011051100274678083484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-45045781630 : Int) * 24011051100274678083484 ≤ (-983706344931169520871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 894855394895958286024 rfl
  have hInt4 : (-983706344931169520871 : Int) * 1099511627776 < ((-45045781630 : Int)+1) * 24011051100274678083484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23116195705378719797459 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P08AtanRatio) = N3.frac (-45045781630) 1099511627776 := root129_rdn_cert (-45045781630 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45045781630 : Int) * 549755813888 = (-22522890815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P08AtanRatio) = q11EdgeS003G009082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P08AtanUp_exact : rup q11EdgeS003G009082P08AtanRatio = q11EdgeS003G009082P08AtanUp := by
  have hBridge1 : q11EdgeS003G009082P08AtanRatio = N3.frac (-983706344931169520871) (24011051100274678083484) := rfl
  have hInt2 : 0 < (24011051100274678083484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-45045781629 : Int)-1) * 24011051100274678083484 < (-983706344931169520871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894855394895958286023 rfl
  have hInt4 : (-983706344931169520871 : Int) * 1099511627776 ≤ (-45045781629 : Int) * 24011051100274678083484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23116195705378719797460 rfl
  have hBridge5 : (rup q11EdgeS003G009082P08AtanRatio) = N3.frac (-45045781629) 1099511627776 := root129_rup_cert (-45045781629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P08AtanUp = N3.frac (-45045781629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-45045781629 : Int) * 1099511627776 = (-45045781629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P08AtanRatio) = q11EdgeS003G009082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P08AtanH0 : Rat := ((1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G009082P08AtanH1 : Rat := ((1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G009082P08AtanH2 : Rat := ((19108733977523977006367658176213225277319576795811973921633219833779149637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G009082P08AtanH3 : Rat := ((9031252248913467938260676466428080604635413842239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G009082P08AtanH4 : Rat := ((3319980478444250528163959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G009082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P08AtanP1 : Rat := ((507280610664411364225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G009082P08AtanP2 : Rat := ((257333617956058104711422815411325609850625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G009082P08AtanP3 : Rat := ((130540354861231488720593961224458989001876261837783854718890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G009082P08AtanP4 : Rat := ((66220590930354470209157448196637436490294629569891593082235491337738574034812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G009082P08AtanP5 : Rat := ((33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G009082P08AtanP6 : Rat := ((17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G009082P08AtanH6_exact : hsum (-q11EdgeS003G009082P08AtanDown ^ 2) 6 0 = q11EdgeS003G009082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge8 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (-507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P08AtanH5_exact : hsum (-q11EdgeS003G009082P08AtanDown ^ 2) 5 1 = q11EdgeS003G009082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge8 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (-507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-507280610664411364225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH6)) = q11EdgeS003G009082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P08AtanDown ^ 2) 5 0 q11EdgeS003G009082P08AtanH6 q11EdgeS003G009082P08AtanH5 q11EdgeS003G009082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_88d11fa6168efab0 : q11EdgeS003G009082P08AtanH4 = N3.frac (3319980478444250528163959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanH4_exact : hsum (-q11EdgeS003G009082P08AtanDown ^ 2) 4 2 = q11EdgeS003G009082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge8 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (-507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P08AtanH4 = N3.frac (3319980478444250528163959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88d11fa6168efab0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-507280610664411364225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-507280610664411364225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH5) = N3.frac (-507280610664411364225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-507280610664411364225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319980478444250528163959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH5)) = N3.frac (3319980478444250528163959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319980478444250528163959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319980478444250528163959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH5)) = q11EdgeS003G009082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P08AtanDown ^ 2) 4 1 q11EdgeS003G009082P08AtanH5 q11EdgeS003G009082P08AtanH4 q11EdgeS003G009082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3c8221146a0c00d : q11EdgeS003G009082P08AtanH3 = N3.frac (9031252248913467938260676466428080604635413842239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanH3_exact : hsum (-q11EdgeS003G009082P08AtanDown ^ 2) 3 3 = q11EdgeS003G009082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge8 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (-507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P08AtanH3 = N3.frac (9031252248913467938260676466428080604635413842239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3c8221146a0c00d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P08AtanH4 = N3.frac (3319980478444250528163959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88d11fa6168efab0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-507280610664411364225 : Int) * (3319980478444250528163959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1684161724499124017803348000560082783666966775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH4) = N3.frac (-1684161724499124017803348000560082783666966775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1684161724499124017803348000560082783666966775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9031252248913467938260676466428080604635413842239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH4)) = N3.frac (9031252248913467938260676466428080604635413842239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9031252248913467938260676466428080604635413842239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9031252248913467938260676466428080604635413842239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH4)) = q11EdgeS003G009082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P08AtanDown ^ 2) 3 2 q11EdgeS003G009082P08AtanH4 q11EdgeS003G009082P08AtanH3 q11EdgeS003G009082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_33cc65a8fa2c9856 : q11EdgeS003G009082P08AtanH2 = N3.frac (19108733977523977006367658176213225277319576795811973921633219833779149637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanH2_exact : hsum (-q11EdgeS003G009082P08AtanDown ^ 2) 2 4 = q11EdgeS003G009082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge8 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (-507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P08AtanH2 = N3.frac (19108733977523977006367658176213225277319576795811973921633219833779149637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_33cc65a8fa2c9856
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P08AtanH3 = N3.frac (9031252248913467938260676466428080604635413842239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3c8221146a0c00d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-507280610664411364225 : Int) * (9031252248913467938260676466428080604635413842239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4581379155893162480297014803737855374979455008867521855459462918499775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH3) = N3.frac (-4581379155893162480297014803737855374979455008867521855459462918499775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4581379155893162480297014803737855374979455008867521855459462918499775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19108733977523977006367658176213225277319576795811973921633219833779149637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH3)) = N3.frac (19108733977523977006367658176213225277319576795811973921633219833779149637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19108733977523977006367658176213225277319576795811973921633219833779149637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19108733977523977006367658176213225277319576795811973921633219833779149637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH3)) = q11EdgeS003G009082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P08AtanDown ^ 2) 2 3 q11EdgeS003G009082P08AtanH3 q11EdgeS003G009082P08AtanH2 q11EdgeS003G009082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_63998a9b8fc12f52 : q11EdgeS003G009082P08AtanH1 = N3.frac (1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanH1_exact : hsum (-q11EdgeS003G009082P08AtanDown ^ 2) 1 5 = q11EdgeS003G009082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge8 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (-507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P08AtanH1 = N3.frac (1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_63998a9b8fc12f52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P08AtanH2 = N3.frac (19108733977523977006367658176213225277319576795811973921633219833779149637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_33cc65a8fa2c9856
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-507280610664411364225 : Int) * (19108733977523977006367658176213225277319576795811973921633219833779149637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1938698048228429871207095114869839937904479706582499509295055962681207292595834223535916707265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH2) = N3.frac (-1938698048228429871207095114869839937904479706582499509295055962681207292595834223535916707265) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1938698048228429871207095114869839937904479706582499509295055962681207292595834223535916707265 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH2)) = N3.frac (1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH2)) = q11EdgeS003G009082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P08AtanDown ^ 2) 1 4 q11EdgeS003G009082P08AtanH2 q11EdgeS003G009082P08AtanH1 q11EdgeS003G009082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c5eb6e19ed01c57 : q11EdgeS003G009082P08AtanH0 = N3.frac (1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanH0_exact : hsum (-q11EdgeS003G009082P08AtanDown ^ 2) 0 6 = q11EdgeS003G009082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge8 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (-507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P08AtanH0 = N3.frac (1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c5eb6e19ed01c57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P08AtanH1 = N3.frac (1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_63998a9b8fc12f52
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-507280610664411364225 : Int) * (1925455853896030277289925772561561950973129679138678398372605769845649873392279037086246278926911 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-976746421371743866284176450605855027439053765885482708954644299843101893032112679285586278596615816661868806575158975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH1) = N3.frac (-976746421371743866284176450605855027439053765885482708954644299843101893032112679285586278596615816661868806575158975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-976746421371743866284176450605855027439053765885482708954644299843101893032112679285586278596615816661868806575158975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH1)) = N3.frac (1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P08AtanDown ^ 2)) * q11EdgeS003G009082P08AtanH1)) = q11EdgeS003G009082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P08AtanDown ^ 2) 0 5 q11EdgeS003G009082P08AtanH1 q11EdgeS003G009082P08AtanH0 q11EdgeS003G009082P08AtanH1_exact hBridge33
theorem q11EdgeS003G009082P08AtanP0_exact : (q11EdgeS003G009082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_693c77d300bf2586 : q11EdgeS003G009082P08AtanP1 = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanP1_exact : (q11EdgeS003G009082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P08AtanP1 = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_693c77d300bf2586
  have hBridge2 : q11EdgeS003G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge10 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (507280610664411364225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P08AtanP0 * (q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (507280610664411364225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (507280610664411364225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P08AtanP0 * (q11EdgeS003G009082P08AtanDown ^ 2)) = q11EdgeS003G009082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08AtanDown ^ 2) 0 q11EdgeS003G009082P08AtanP0 q11EdgeS003G009082P08AtanP1 q11EdgeS003G009082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da469f7940a15067 : q11EdgeS003G009082P08AtanP2 = N3.frac (257333617956058104711422815411325609850625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanP2_exact : (q11EdgeS003G009082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P08AtanP2 = N3.frac (257333617956058104711422815411325609850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da469f7940a15067
  have hBridge2 : q11EdgeS003G009082P08AtanP1 = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_693c77d300bf2586
  have hBridge3 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge10 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (507280610664411364225 : Int) * (507280610664411364225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (257333617956058104711422815411325609850625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P08AtanP1 * (q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (257333617956058104711422815411325609850625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (257333617956058104711422815411325609850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (257333617956058104711422815411325609850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P08AtanP1 * (q11EdgeS003G009082P08AtanDown ^ 2)) = q11EdgeS003G009082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08AtanDown ^ 2) 1 q11EdgeS003G009082P08AtanP1 q11EdgeS003G009082P08AtanP2 q11EdgeS003G009082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_abdc6bbabd449229 : q11EdgeS003G009082P08AtanP3 = N3.frac (130540354861231488720593961224458989001876261837783854718890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanP3_exact : (q11EdgeS003G009082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P08AtanP3 = N3.frac (130540354861231488720593961224458989001876261837783854718890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_abdc6bbabd449229
  have hBridge2 : q11EdgeS003G009082P08AtanP2 = N3.frac (257333617956058104711422815411325609850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_da469f7940a15067
  have hBridge3 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge10 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (257333617956058104711422815411325609850625 : Int) * (507280610664411364225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (130540354861231488720593961224458989001876261837783854718890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P08AtanP2 * (q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (130540354861231488720593961224458989001876261837783854718890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130540354861231488720593961224458989001876261837783854718890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (130540354861231488720593961224458989001876261837783854718890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P08AtanP2 * (q11EdgeS003G009082P08AtanDown ^ 2)) = q11EdgeS003G009082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08AtanDown ^ 2) 2 q11EdgeS003G009082P08AtanP2 q11EdgeS003G009082P08AtanP3 q11EdgeS003G009082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7de8a700db57f441 : q11EdgeS003G009082P08AtanP4 = N3.frac (66220590930354470209157448196637436490294629569891593082235491337738574034812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanP4_exact : (q11EdgeS003G009082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P08AtanP4 = N3.frac (66220590930354470209157448196637436490294629569891593082235491337738574034812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7de8a700db57f441
  have hBridge2 : q11EdgeS003G009082P08AtanP3 = N3.frac (130540354861231488720593961224458989001876261837783854718890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_abdc6bbabd449229
  have hBridge3 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge10 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130540354861231488720593961224458989001876261837783854718890625 : Int) * (507280610664411364225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (66220590930354470209157448196637436490294629569891593082235491337738574034812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P08AtanP3 * (q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (66220590930354470209157448196637436490294629569891593082235491337738574034812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66220590930354470209157448196637436490294629569891593082235491337738574034812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (66220590930354470209157448196637436490294629569891593082235491337738574034812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P08AtanP3 * (q11EdgeS003G009082P08AtanDown ^ 2)) = q11EdgeS003G009082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08AtanDown ^ 2) 3 q11EdgeS003G009082P08AtanP3 q11EdgeS003G009082P08AtanP4 q11EdgeS003G009082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c7c2f982e715c5f : q11EdgeS003G009082P08AtanP5 = N3.frac (33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanP5_exact : (q11EdgeS003G009082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P08AtanP5 = N3.frac (33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c7c2f982e715c5f
  have hBridge2 : q11EdgeS003G009082P08AtanP4 = N3.frac (66220590930354470209157448196637436490294629569891593082235491337738574034812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7de8a700db57f441
  have hBridge3 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge10 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66220590930354470209157448196637436490294629569891593082235491337738574034812890625 : Int) * (507280610664411364225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P08AtanP4 * (q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P08AtanP4 * (q11EdgeS003G009082P08AtanDown ^ 2)) = q11EdgeS003G009082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08AtanDown ^ 2) 4 q11EdgeS003G009082P08AtanP4 q11EdgeS003G009082P08AtanP5 q11EdgeS003G009082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_37d252c5ab26b2ff : q11EdgeS003G009082P08AtanP6 = N3.frac (17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanP6_exact : (q11EdgeS003G009082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P08AtanP6 = N3.frac (17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_37d252c5ab26b2ff
  have hBridge2 : q11EdgeS003G009082P08AtanP5 = N3.frac (33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c7c2f982e715c5f
  have hBridge3 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22522890815 : Int) * (-22522890815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (507280610664411364225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P08AtanDown ^ 2) = (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanDown) := pow_two q11EdgeS003G009082P08AtanDown
  have hBridge10 : (q11EdgeS003G009082P08AtanDown ^ 2) = N3.frac (507280610664411364225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33592421805708396323750693421727059975780564004162095777350898554584395269330100592989476552771962890625 : Int) * (507280610664411364225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P08AtanP5 * (q11EdgeS003G009082P08AtanDown ^ 2)) = N3.frac (17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P08AtanP5 * (q11EdgeS003G009082P08AtanDown ^ 2)) = q11EdgeS003G009082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P08AtanDown ^ 2) 5 q11EdgeS003G009082P08AtanP5 q11EdgeS003G009082P08AtanP6 q11EdgeS003G009082P08AtanP5_exact hBridge19
def q11EdgeS003G009082P08AtanSeries : QI := ⟨((-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635 : Rat) / (9009 * 2 ^ 507)), ((-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G009082P08AtanShifted : QI := ⟨((367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G009082P08AtanPositive : QI := ⟨((2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G009082P08AtanValue : QI := ⟨((1502772542117 : Rat) / 1099511627776), ((1502772542119 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f3d3247db82fd448 : q11EdgeS003G009082P08AtanSeries.lo = N3.frac (-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_859ab0cef0b838d3 : q11EdgeS003G009082P08AtanSeries.hi = N3.frac (-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanSeries_exact : atser q11EdgeS003G009082P08AtanRatio = q11EdgeS003G009082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P08AtanRatio q11EdgeS003G009082P08AtanDown q11EdgeS003G009082P08AtanUp q11EdgeS003G009082P08AtanH0 q11EdgeS003G009082P08AtanP6 q11EdgeS003G009082P08AtanSeries
    q11EdgeS003G009082P08AtanDown_exact q11EdgeS003G009082P08AtanUp_exact q11EdgeS003G009082P08AtanH0_exact q11EdgeS003G009082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P08AtanDown = N3.frac (-22522890815) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G009082P08AtanUp = N3.frac (-45045781629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082P08AtanH0 = N3.frac (1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c5eb6e19ed01c57
  have hBridge7 : q11EdgeS003G009082P08AtanP6 = N3.frac (17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_37d252c5ab26b2ff
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22522890815 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22522890814 rfl
  have hBridge11 : q11EdgeS003G009082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-22522890815 : Int) * (1746581032401116198156715810070963704455457542357798007907888064765263150116412172358159950658059162684393695819512744257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-39338053892320317415211614449212592917278199257392922195933869459949670534814905897559797642977253920950921515417207485401429299455 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanH0) = N3.frac (-39338053892320317415211614449212592917278199257392922195933869459949670534814905897559797642977253920950921515417207485401429299455) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G009082P08AtanDown) = N3.frac (22522890815) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22522890815) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22522890815 : Int) * (17040784247296243568786362740896863223139958908282150474058254636282512693887886408965311826115478113549483350741230712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (383807723003825252859421190074204185550770275954825474340614559122458570898288383440248155382027179132997185608405088665160159912109375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G009082P08AtanDown) * q11EdgeS003G009082P08AtanP6) = N3.frac (383807723003825252859421190074204185550770275954825474340614559122458570898288383440248155382027179132997185608405088665160159912109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (383807723003825252859421190074204185550770275954825474340614559122458570898288383440248155382027179132997185608405088665160159912109375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (383807723003825252859421190074204185550770275954825474340614559122458570898288383440248155382027179132997185608405088665160159912109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G009082P08AtanDown) * q11EdgeS003G009082P08AtanP6) / (13 : Rat)) = N3.frac (383807723003825252859421190074204185550770275954825474340614559122458570898288383440248155382027179132997185608405088665160159912109375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-39338053892320317415211614449212592917278199257392922195933869459949670534814905897559797642977253920950921515417207485401429299455 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (383807723003825252859421190074204185550770275954825474340614559122458570898288383440248155382027179132997185608405088665160159912109375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanH0) - (((-q11EdgeS003G009082P08AtanDown) * q11EdgeS003G009082P08AtanP6) / (13 : Rat))) = N3.frac (-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-39338053892320317415211614449212592917278199257392922195933869459949670534814905897559797642977253920950921515417207485401429299455 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (383807723003825252859421190074204185550770275954825474340614559122458570898288383440248155382027179132997185608405088665160159912109375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-154559564392407827438724117482236141919906144151269854142139444590055226370360851353324525666740089324949522438989840304207693593304546224491620551619488885 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanH0) + (((-q11EdgeS003G009082P08AtanDown) * q11EdgeS003G009082P08AtanP6) / (13 : Rat))) = N3.frac (-154559564392407827438724117482236141919906144151269854142139444590055226370360851353324525666740089324949522438989840304207693593304546224491620551619488885) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-45045781629 : Int) * 549755813888 - (-22522890815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G009082P08AtanUp - q11EdgeS003G009082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-154559564392407827438724117482236141919906144151269854142139444590055226370360851353324525666740089324949522438989840304207693593304546224491620551619488885 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanH0) + (((-q11EdgeS003G009082P08AtanDown) * q11EdgeS003G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P08AtanUp - q11EdgeS003G009082P08AtanDown)) = N3.frac (-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G009082P08AtanSeries.lo = N3.frac (-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3d3247db82fd448
  have hBridge53 : q11EdgeS003G009082P08AtanSeries.hi = N3.frac (-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_859ab0cef0b838d3
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanH0) - (((-q11EdgeS003G009082P08AtanDown) * q11EdgeS003G009082P08AtanP6) / (13 : Rat))) = q11EdgeS003G009082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G009082P08AtanDown * q11EdgeS003G009082P08AtanH0) + (((-q11EdgeS003G009082P08AtanDown) * q11EdgeS003G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P08AtanUp - q11EdgeS003G009082P08AtanDown)) = q11EdgeS003G009082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_eb82848707dc034a : q11EdgeS003G009082P08AtanShifted.lo = N3.frac (367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2559764e53bf10f : q11EdgeS003G009082P08AtanShifted.hi = N3.frac (367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanShifted_exact : atanS q11EdgeS003G009082P08AtanReduced = q11EdgeS003G009082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P08AtanReduced q11EdgeS003G009082P08AtanRatio q11EdgeS003G009082P08AtanIndex q11EdgeS003G009082P08AtanSeries q11EdgeS003G009082P08AtanShifted
    q11EdgeS003G009082P08AtanIndex_exact q11EdgeS003G009082P08AtanRatio_exact q11EdgeS003G009082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G009082P08AtanSeries.lo = N3.frac (-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3d3247db82fd448
  have hBridge9 : q11EdgeS003G009082P08AtanSeries.hi = N3.frac (-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_859ab0cef0b838d3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-154559564392407827970681621565537942383063913594116855315507047063443333806452630297052104931767788773133465798479510582541792846553999114403602189803082635 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G009082P08AtanSeries.lo) = N3.frac (367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-154559564388974742393582909717036336079670959184413272029435742795854769211026748082447173558382687264097593829593004266308187701499725568620684496648252533 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G009082P08AtanSeries.hi) = N3.frac (367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G009082P08AtanShifted.lo = N3.frac (367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb82848707dc034a
  have hBridge21 : q11EdgeS003G009082P08AtanShifted.hi = N3.frac (367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2559764e53bf10f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G009082P08AtanSeries.lo) = q11EdgeS003G009082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G009082P08AtanSeries.hi) = q11EdgeS003G009082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G009082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8dee4087ffed8f17 : q11EdgeS003G009082P08AtanPositive.lo = N3.frac (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf631a0d08504d72 : q11EdgeS003G009082P08AtanPositive.hi = N3.frac (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P08AtanPositive_exact : atanP q11EdgeS003G009082P08AtanMagnitude = q11EdgeS003G009082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P08AtanMagnitude q11EdgeS003G009082P08AtanReduced q11EdgeS003G009082P08AtanShifted q11EdgeS003G009082P08AtanPositive
    q11EdgeS003G009082P08AtanReduced_exact q11EdgeS003G009082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P08AtanMagnitude = N3.frac (5707524161531169520871) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (5707524161531169520871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4526569707381169520870 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P08AtanShifted.lo = N3.frac (367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb82848707dc034a
  have hBridge24 : q11EdgeS003G009082P08AtanShifted.hi = N3.frac (367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2559764e53bf10f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (367243548342049241666538340382816804296641158703092285316548182755188671789997598547258159879416891422683273264227255510867484542258717681976386998573234303953791256161799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P08AtanShifted.hi) = N3.frac (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (367243548340412218892486604647374208870667336176038517863723993242484838643105835322651399314341785729981276787148766027278634660035396793556396702783691262943667146658297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P08AtanShifted.lo) = N3.frac (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P08AtanPositive.lo = N3.frac (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8dee4087ffed8f17
  have hBridge46 : q11EdgeS003G009082P08AtanPositive.hi = N3.frac (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf631a0d08504d72
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P08AtanShifted.hi) = q11EdgeS003G009082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P08AtanShifted.lo) = q11EdgeS003G009082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P08AtanValue_exact : atanI q11EdgeS003G009082P08AtanArgument = q11EdgeS003G009082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P08AtanArgument q11EdgeS003G009082P08AtanMagnitude q11EdgeS003G009082P08AtanPositive q11EdgeS003G009082P08AtanValue
    q11EdgeS003G009082P08AtanMagnitude_exact q11EdgeS003G009082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P08AtanArgument = N3.frac (5707524161531169520871) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (5707524161531169520871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5707524161531169520871 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P08AtanPositive.lo = N3.frac (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8dee4087ffed8f17
  have hBridge10 : q11EdgeS003G009082P08AtanPositive.hi = N3.frac (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf631a0d08504d72
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1502772542117 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1338753822303498355597589567953651131153520376512589726072266157239041251743284290348534325178358212565951480669100046541990728591114853528178812375184551962030907857043456 rfl
  have hInt13 : (2460072489067679387480552556573408593277752495341332343331862745793714789414189614905940808345667013788092706471838796052881198985540610370648585166785035244811457734578681 : Int) * 1099511627776 < ((1502772542117 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 461171469843495181203486236411573524749783346192608680205503125913917083938460891837951286501577734197496891969156098460575083434146468860580752142191448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P08AtanPositive.lo) = N3.frac (1502772542117) 1099511627776 := root129_rdn_cert (1502772542117 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1502772542119 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1338754115055705771329856423770627279763925742436340038293962837737305422644102480838781089147980824435137606773391868958630520549928648383414995055259942237953751030693887 rfl
  have hInt17 : (2460072489069316410263603918769586156387731696890212234064203453919944614592470224546312360589150845391727131007316965270287290730955211984081404522700884897765379666669063 : Int) * 1099511627776 ≤ (1502772542119 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 461171177091287765471219380594597376139377980268858367983806445415652913037642701347704522531955122328310765864864276043935291475332674005344569462116057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G009082P08AtanPositive.hi) = N3.frac (1502772542119) 1099511627776 := root129_rup_cert (1502772542119 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P08AtanValue.lo = N3.frac (1502772542117) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G009082P08AtanValue.hi = N3.frac (1502772542119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1502772542117 : Int) * 1099511627776 = (1502772542117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P08AtanPositive.lo) = q11EdgeS003G009082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1502772542119 : Int) * 1099511627776 = (1502772542119 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P08AtanPositive.hi) = q11EdgeS003G009082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P08 : EV := ⟨⟨((-713431622445 : Rat) / 1099511627776), ((-356715811209 : Rat) / 549755813888)⟩, ⟨((19616170165 : Rat) / 137438953472), ((78464680671 : Rat) / 549755813888)⟩, ⟨((1502772542117 : Rat) / 1099511627776), ((1502772542119 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G009082P08AtU_exact : edge q11EdgeS003G009082P08U q11EdgeS003G009082Y = q11EdgeS003G009082P08 := by
  refine q11Edge082_exact q11EdgeS003G009082P08U q11EdgeS003G009082Y q11EdgeS003G009082P08LogArgument q11EdgeS003G009082P08AtanArgument q11EdgeS003G009082P08LogValue q11EdgeS003G009082P08AtanValue q11EdgeS003G009082P08
    q11EdgeS003G009082P08LogArgument_exact q11EdgeS003G009082P08AtanArgument_exact q11EdgeS003G009082P08LogValue_exact q11EdgeS003G009082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P08U = N3.frac (5707524161531169520871) (5053189428987880645000) := rfl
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
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (5707524161531169520871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5707524161531169520871 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P08LogValue.lo = N3.frac (19616170165) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G009082P08LogValue.hi = N3.frac (78464680671) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (19616170165 : Int) * (137438953472 : Int) = (19616170165 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.lo) = N3.frac (19616170165) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78464680671 : Int) * (549755813888 : Int) = (78464680671 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.hi) = N3.frac (78464680671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P08AtanValue.lo = N3.frac (1502772542117) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G009082P08AtanValue.hi = N3.frac (1502772542119) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((19616170165 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117822783307 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.lo) - (1 : Rat)) = N3.frac (-117822783307) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5707524161531169520871 : Int) * (-117822783307 : Int) * (694505066815867576020044349440000 : Int) = (-672476382503553851783866846900397 : Int) * 5053189428987880645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.lo) - (1 : Rat))) = N3.frac (-672476382503553851783866846900397) (694505066815867576020044349440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (1502772542117 : Int) * (8681313335198344700250554368 : Int) = (2772978011230296281930546875 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P08AtanValue.lo) = N3.frac (2772978011230296281930546875) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (694505066815867576020044349440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-672476382503553851783866846900397 : Int) * 8681313335198344700250554368 + (2772978011230296281930546875 : Int) * 694505066815867576020044349440000) * (694505066815867576020044349440000 : Int) = (-450638141605130149229423096900397 : Int) * 694505066815867576020044349440000 * 8681313335198344700250554368 := rfl
  have hBridge57 : ((q11EdgeS003G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P08AtanValue.lo)) = N3.frac (-450638141605130149229423096900397) (694505066815867576020044349440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78464680671 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-471291133217 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.hi) - (1 : Rat)) = N3.frac (-471291133217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5707524161531169520871 : Int) * (-471291133217 : Int) * (2778020267263470304080177397760000 : Int) = (-2689905529951432641358624522872007 : Int) * 5053189428987880645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2689905529951432641358624522872007) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (1502772542119 : Int) * (8681313335198344700250554368 : Int) = (2772978011233986764599765625 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P08AtanValue.hi) = N3.frac (2772978011233986764599765625) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2689905529951432641358624522872007 : Int) * 8681313335198344700250554368 + (2772978011233986764599765625 : Int) * 2778020267263470304080177397760000) * (2778020267263470304080177397760000 : Int) = (-1802552566356556876686699522872007 : Int) * 2778020267263470304080177397760000 * 8681313335198344700250554368 := rfl
  have hBridge77 : ((q11EdgeS003G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P08AtanValue.hi)) = N3.frac (-1802552566356556876686699522872007) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (694505066815867576020044349440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-713431622445 : Int) * 694505066815867576020044349440000 ≤ (-450638141605130149229423096900397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 509295018672834715467241570172928 rfl
  have hInt80 : (-450638141605130149229423096900397 : Int) * 1099511627776 < ((-713431622445 : Int)+1) * 694505066815867576020044349440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185210048143032860552802779267071 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P08AtanValue.lo))) = N3.frac (-713431622445) 1099511627776 := root129_rdn_cert (-713431622445 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2778020267263470304080177397760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-713431622418 : Int)-1) * 2778020267263470304080177397760000 < (-1802552566356556876686699522872007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137507275628738379247337307373567 rfl
  have hInt84 : (-1802552566356556876686699522872007 : Int) * 1099511627776 ≤ (-713431622418 : Int) * 2778020267263470304080177397760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2640512991634731924832840090386432 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P08AtanValue.hi))) = N3.frac (-713431622418) 1099511627776 := root129_rup_cert (-713431622418 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P08.g.lo = N3.frac (-713431622445) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-713431622445 : Int) * 1099511627776 = (-713431622445 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P08AtanValue.lo))) = q11EdgeS003G009082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P08.g.hi = N3.frac (-356715811209) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-713431622418 : Int) * 549755813888 = (-356715811209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P08AtanValue.hi))) = q11EdgeS003G009082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P08.l.lo = N3.frac (19616170165) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19616170165 : Int) * 137438953472 = (19616170165 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.lo) = q11EdgeS003G009082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P08.l.hi = N3.frac (78464680671) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78464680671 : Int) * 549755813888 = (78464680671 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P08LogValue.hi) = q11EdgeS003G009082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P08.a.lo = N3.frac (1502772542117) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1502772542117 : Int) * 1099511627776 = (1502772542117 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G009082P08AtanValue.lo = q11EdgeS003G009082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P08.a.hi = N3.frac (1502772542119) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1502772542119 : Int) * 1099511627776 = (1502772542119 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G009082P08AtanValue.hi = q11EdgeS003G009082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P08_exact : edge (q11EdgeS003G009082X - pinnedEdge 8) q11EdgeS003G009082Y = q11EdgeS003G009082P08 := by
  rw [q11EdgeS003G009082P08U_exact]
  exact q11EdgeS003G009082P08AtU_exact

end Li2Lean.P0.Q11Data
end
