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
def q11EdgeS003G009082P01U : Rat := ((5064532455947782542623 : Rat) / 2526594714493940322500)
def q11EdgeS003G009082P01LogArgument : Rat := ((25998152353042659033747125407030918811720129 : Rat) / 6383680851308715811963887572191404006250000)
def q11EdgeS003G009082P01AtanArgument : Rat := ((5064532455947782542623 : Rat) / 590477227075000000000)
theorem q11EdgeS003G009082P01U_exact : q11EdgeS003G009082X - pinnedEdge 1 = q11EdgeS003G009082P01U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (12 : Int) * 5053189428987880645000) * (2526594714493940322500 : Int) = (5064532455947782542623 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 1) = N3.frac (5064532455947782542623) (2526594714493940322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P01U = N3.frac (5064532455947782542623) (2526594714493940322500) := rfl
  have hInt9 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5064532455947782542623 : Int) * 2526594714493940322500 = (5064532455947782542623 : Int) * 2526594714493940322500 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 1) = q11EdgeS003G009082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P01LogArgument_exact : q11EdgeS003G009082P01U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P01LogArgument := by
  have hBridge1 : q11EdgeS003G009082P01U = N3.frac (5064532455947782542623) (2526594714493940322500) := rfl
  have hInt2 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5064532455947782542623 : Int) * (5064532455947782542623 : Int) * (6383680851308715811963887572191404006250000 : Int) = (25649488997348477920691500407030918811720129 : Int) * 2526594714493940322500 * 2526594714493940322500 := rfl
  have hBridge6 : (q11EdgeS003G009082P01U * q11EdgeS003G009082P01U) = N3.frac (25649488997348477920691500407030918811720129) (6383680851308715811963887572191404006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01U ^ 2) = (q11EdgeS003G009082P01U * q11EdgeS003G009082P01U) := pow_two q11EdgeS003G009082P01U
  have hBridge8 : (q11EdgeS003G009082P01U ^ 2) = N3.frac (25649488997348477920691500407030918811720129) (6383680851308715811963887572191404006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25649488997348477920691500407030918811720129 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 6383680851308715811963887572191404006250000) * (6383680851308715811963887572191404006250000 : Int) = (25998152353042659033747125407030918811720129 : Int) * 6383680851308715811963887572191404006250000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P01U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (25998152353042659033747125407030918811720129) (6383680851308715811963887572191404006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P01LogArgument = N3.frac (25998152353042659033747125407030918811720129) (6383680851308715811963887572191404006250000) := rfl
  have hInt23 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25998152353042659033747125407030918811720129 : Int) * 6383680851308715811963887572191404006250000 = (25998152353042659033747125407030918811720129 : Int) * 6383680851308715811963887572191404006250000 := rfl
  have hBridge26 : ((q11EdgeS003G009082P01U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P01AtanArgument_exact : q11EdgeS003G009082P01U / q11EdgeS003G009082Y = q11EdgeS003G009082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P01U = N3.frac (5064532455947782542623) (2526594714493940322500) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5064532455947782542623 : Int) * 1010637885797576129 * (590477227075000000000 : Int) = (5064532455947782542623 : Int) * 2526594714493940322500 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P01U / q11EdgeS003G009082Y) = N3.frac (5064532455947782542623) (590477227075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P01AtanArgument = N3.frac (5064532455947782542623) (590477227075000000000) := rfl
  have hInt10 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5064532455947782542623 : Int) * 590477227075000000000 = (5064532455947782542623 : Int) * 590477227075000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P01U / q11EdgeS003G009082Y) = q11EdgeS003G009082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P01LogK : Int := 2
def q11EdgeS003G009082P01LogDown : Rat := ((1119466632131 : Rat) / 1099511627776)
def q11EdgeS003G009082P01LogUp : Rat := ((279866658033 : Rat) / 274877906944)
def q11EdgeS003G009082P01LogY : Rat := ((19955004355 : Rat) / 2218978259907)
theorem q11EdgeS003G009082P01LogK_exact : logRed q11EdgeS003G009082P01LogArgument = q11EdgeS003G009082P01LogK := by
  have hBridge1 : q11EdgeS003G009082P01LogArgument = N3.frac (25998152353042659033747125407030918811720129) (6383680851308715811963887572191404006250000) := rfl
  have hInt2 : (6383680851308715811963887572191404006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (219529903137447791829881556800271324705969 : Int) * 25998152353042659033747125407030918811720129 + (-894056579699782350879849531778983977165447 : Int) * 6383680851308715811963887572191404006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P01LogArgument.num = (25998152353042659033747125407030918811720129 : Int) ∧ q11EdgeS003G009082P01LogArgument.den = (6383680851308715811963887572191404006250000 : Nat) := N3.canonical hInt2 (219529903137447791829881556800271324705969) (-894056579699782350879849531778983977165447) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25998152353042659033747125407030918811720129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25998152353042659033747125407030918811720129 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25998152353042659033747125407030918811720129 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6383680851308715811963887572191404006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6383680851308715811963887572191404006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6383680851308715811963887572191404006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25998152353042659033747125407030918811720129 : Int) * 1 * (25534723405234863247855550288765616025000000 : Int) = (25998152353042659033747125407030918811720129 : Int) * 6383680851308715811963887572191404006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P01LogArgument / pow2z (2 : Int)) = N3.frac (25998152353042659033747125407030918811720129) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (25998152353042659033747125407030918811720129 : Int) * 3 ≤ (4 : Int) * 25534723405234863247855550288765616025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24144436561811475890180824933969707664839613 rfl
  have hBridge42 : (q11EdgeS003G009082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt45 : (2 : Int) * 25534723405234863247855550288765616025000000 ≤ (25998152353042659033747125407030918811720129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26925010248658250605530275643561524385160387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25998152353042659033747125407030918811720129 : Int) - (Nat.log2 6383680851308715811963887572191404006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G009082P01LogDown_exact : rdn (q11EdgeS003G009082P01LogArgument / pow2z q11EdgeS003G009082P01LogK) = q11EdgeS003G009082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogArgument = N3.frac (25998152353042659033747125407030918811720129) (6383680851308715811963887572191404006250000) := rfl
  have hInt10 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25998152353042659033747125407030918811720129 : Int) * 1 * (25534723405234863247855550288765616025000000 : Int) = (25998152353042659033747125407030918811720129 : Int) * 6383680851308715811963887572191404006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P01LogArgument / pow2z q11EdgeS003G009082P01LogK) = N3.frac (25998152353042659033747125407030918811720129) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25534723405234863247855550288765616025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1119466632131 : Int) * 25534723405234863247855550288765616025000000 ≤ (25998152353042659033747125407030918811720129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7486365419451983305223401095025204059703104 rfl
  have hInt18 : (25998152353042659033747125407030918811720129 : Int) * 1099511627776 < ((1119466632131 : Int)+1) * 25534723405234863247855550288765616025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18048357985782879942632149193740411965296895 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P01LogArgument / pow2z q11EdgeS003G009082P01LogK)) = N3.frac (1119466632131) 1099511627776 := root129_rdn_cert (1119466632131 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P01LogDown = N3.frac (1119466632131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1119466632131 : Int) * 1099511627776 = (1119466632131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P01LogArgument / pow2z q11EdgeS003G009082P01LogK)) = q11EdgeS003G009082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P01LogUp_exact : rup (q11EdgeS003G009082P01LogArgument / pow2z q11EdgeS003G009082P01LogK) = q11EdgeS003G009082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogArgument = N3.frac (25998152353042659033747125407030918811720129) (6383680851308715811963887572191404006250000) := rfl
  have hInt10 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25998152353042659033747125407030918811720129 : Int) * 1 * (25534723405234863247855550288765616025000000 : Int) = (25998152353042659033747125407030918811720129 : Int) * 6383680851308715811963887572191404006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P01LogArgument / pow2z q11EdgeS003G009082P01LogK) = N3.frac (25998152353042659033747125407030918811720129) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25534723405234863247855550288765616025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1119466632132 : Int)-1) * 25534723405234863247855550288765616025000000 < (25998152353042659033747125407030918811720129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7486365419451983305223401095025204059703103 rfl
  have hInt18 : (25998152353042659033747125407030918811720129 : Int) * 1099511627776 ≤ (1119466632132 : Int) * 25534723405234863247855550288765616025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18048357985782879942632149193740411965296896 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P01LogArgument / pow2z q11EdgeS003G009082P01LogK)) = N3.frac (1119466632132) 1099511627776 := root129_rup_cert (1119466632132 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P01LogUp = N3.frac (279866658033) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1119466632132 : Int) * 274877906944 = (279866658033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P01LogArgument / pow2z q11EdgeS003G009082P01LogK)) = q11EdgeS003G009082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P01LogY_exact : logCoordinate q11EdgeS003G009082P01LogDown = q11EdgeS003G009082P01LogY := by
  have hBridge1 : q11EdgeS003G009082P01LogDown = N3.frac (1119466632131) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1119466632131 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (19955004355 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P01LogDown - (1 : Rat)) = N3.frac (19955004355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1119466632131 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2218978259907 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P01LogDown + (1 : Rat)) = N3.frac (2218978259907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19955004355 : Int) * 1099511627776 * (2218978259907 : Int) = (19955004355 : Int) * 1099511627776 * (2218978259907 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P01LogDown - (1 : Rat)) / (q11EdgeS003G009082P01LogDown + (1 : Rat))) = N3.frac (19955004355) (2218978259907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P01LogDown = ((q11EdgeS003G009082P01LogDown - (1 : Rat)) / (q11EdgeS003G009082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P01LogDown = N3.frac (19955004355) (2218978259907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt23 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19955004355 : Int) * 2218978259907 = (19955004355 : Int) * 2218978259907 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P01LogDown = q11EdgeS003G009082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P01LogH0 : Rat := ((6753345462587578866930377352164029834713495188252092015387673554479049785433366497118739075373849915414152576530412277388156 : Rat) / 6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581)
def q11EdgeS003G009082P01LogH1 : Rat := ((457194485191447940490403790966413556349141699566502282057924304007566623489542118130221063361501903 : Rat) / 1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269)
def q11EdgeS003G009082P01LogH2 : Rat := ((278560900277102597763596794486226570660448233949189719105895609437701372256 : Rat) / 1392724044741161217252179559866682626551123407417604324690328985292226206905)
def q11EdgeS003G009082P01LogH3 : Rat := ((8081988958634673761763402560695358484192891116167 : Rat) / 56570364179064168076537586076326480491075172225469)
def q11EdgeS003G009082P01LogH4 : Rat := ((182377419249589719531412 : Rat) / 1641288172646632547882883)
def q11EdgeS003G009082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P01LogP1 : Rat := ((398202198808068966025 : Rat) / 4923864517939897643648649)
def q11EdgeS003G009082P01LogP2 : Rat := ((158564991135580881466460099752712604300625 : Rat) / 24244441791027500604230394032711348781889359525201)
def q11EdgeS003G009082P01LogP3 : Rat := ((63140928124170271441414008475189914018905960119941012011265625 : Rat) / 119376346692099532907329676560001367990096292064366084973456770167905103449)
def q11EdgeS003G009082P01LogP4 : Rat := ((25142856413826843517384800457518256422256667561826846109060991196779269245375390625 : Rat) / 587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401)
def q11EdgeS003G009082P01LogP5 : Rat := ((10011940708301408665260775708457785150227945547968512169883411706051865074385333291249167665324228515625 : Rat) / 2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249)
def q11EdgeS003G009082P01LogP6 : Rat := ((3986776804381636353063812564481147600755447411931671232844241613464100216728385061219358715087361273536564926751914306640625 : Rat) / 14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601)
theorem q11EdgeS003G009082P01LogH6_exact : hsum (q11EdgeS003G009082P01LogY ^ 2) 6 0 = q11EdgeS003G009082P01LogH6 := by
  have hBridge1 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt2 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge6 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge8 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P01LogH5_exact : hsum (q11EdgeS003G009082P01LogY ^ 2) 5 1 = q11EdgeS003G009082P01LogH5 := by
  have hBridge1 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt2 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge6 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge8 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (398202198808068966025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4923864517939897643648649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH6)) = q11EdgeS003G009082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 5 0 q11EdgeS003G009082P01LogH6 q11EdgeS003G009082P01LogH5 q11EdgeS003G009082P01LogH6_exact hBridge32
theorem q11EdgeS003G009082P01LogH4_exact : hsum (q11EdgeS003G009082P01LogY ^ 2) 4 2 = q11EdgeS003G009082P01LogH4 := by
  have hBridge1 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt2 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge6 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge8 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogH4 = N3.frac (182377419249589719531412) (1641288172646632547882883) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (398202198808068966025 : Int) * (1 : Int) * (4923864517939897643648649 : Int) = (36200199891642633275 : Int) * 4923864517939897643648649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH5) = N3.frac (36200199891642633275) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1641288172646632547882883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4923864517939897643648649 + (36200199891642633275 : Int) * 9) * (1641288172646632547882883 : Int) = (182377419249589719531412 : Int) * 9 * 4923864517939897643648649 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH5)) = N3.frac (182377419249589719531412) (1641288172646632547882883) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1641288172646632547882883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1641288172646632547882883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182377419249589719531412 : Int) * 1641288172646632547882883 = (182377419249589719531412 : Int) * 1641288172646632547882883 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH5)) = q11EdgeS003G009082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 4 1 q11EdgeS003G009082P01LogH5 q11EdgeS003G009082P01LogH4 q11EdgeS003G009082P01LogH5_exact hBridge32
theorem q11EdgeS003G009082P01LogH3_exact : hsum (q11EdgeS003G009082P01LogY ^ 2) 3 3 = q11EdgeS003G009082P01LogH3 := by
  have hBridge1 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt2 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge6 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge8 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogH3 = N3.frac (8081988958634673761763402560695358484192891116167) (56570364179064168076537586076326480491075172225469) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P01LogH4 = N3.frac (182377419249589719531412) (1641288172646632547882883) := rfl
  have hInt19 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1641288172646632547882883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8081480597009166868076798010903782927296453175067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (398202198808068966025 : Int) * (182377419249589719531412 : Int) * (8081480597009166868076798010903782927296453175067 : Int) = (72623089358127669514935684510793842348277300 : Int) * 4923864517939897643648649 * 1641288172646632547882883 := rfl
  have hBridge23 : ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH4) = N3.frac (72623089358127669514935684510793842348277300) (8081480597009166868076798010903782927296453175067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8081480597009166868076798010903782927296453175067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56570364179064168076537586076326480491075172225469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8081480597009166868076798010903782927296453175067 + (72623089358127669514935684510793842348277300 : Int) * 7) * (56570364179064168076537586076326480491075172225469 : Int) = (8081988958634673761763402560695358484192891116167 : Int) * 7 * 8081480597009166868076798010903782927296453175067 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH4)) = N3.frac (8081988958634673761763402560695358484192891116167) (56570364179064168076537586076326480491075172225469) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56570364179064168076537586076326480491075172225469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56570364179064168076537586076326480491075172225469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8081988958634673761763402560695358484192891116167 : Int) * 56570364179064168076537586076326480491075172225469 = (8081988958634673761763402560695358484192891116167 : Int) * 56570364179064168076537586076326480491075172225469 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH4)) = q11EdgeS003G009082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 3 2 q11EdgeS003G009082P01LogH4 q11EdgeS003G009082P01LogH3 q11EdgeS003G009082P01LogH4_exact hBridge32
theorem q11EdgeS003G009082P01LogH2_exact : hsum (q11EdgeS003G009082P01LogY ^ 2) 2 4 = q11EdgeS003G009082P01LogH2 := by
  have hBridge1 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt2 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge6 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge8 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogH2 = N3.frac (278560900277102597763596794486226570660448233949189719105895609437701372256) (1392724044741161217252179559866682626551123407417604324690328985292226206905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P01LogH3 = N3.frac (8081988958634673761763402560695358484192891116167) (56570364179064168076537586076326480491075172225469) := rfl
  have hInt19 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56570364179064168076537586076326480491075172225469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278544808948232243450435911973336525310224681483520864938065797058445241381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (398202198808068966025 : Int) * (8081988958634673761763402560695358484192891116167 : Int) * (278544808948232243450435911973336525310224681483520864938065797058445241381 : Int) = (3218265774070862632176502578009070044710493133770833565962475851226175 : Int) * 4923864517939897643648649 * 56570364179064168076537586076326480491075172225469 := rfl
  have hBridge23 : ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH3) = N3.frac (3218265774070862632176502578009070044710493133770833565962475851226175) (278544808948232243450435911973336525310224681483520864938065797058445241381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278544808948232243450435911973336525310224681483520864938065797058445241381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1392724044741161217252179559866682626551123407417604324690328985292226206905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278544808948232243450435911973336525310224681483520864938065797058445241381 + (3218265774070862632176502578009070044710493133770833565962475851226175 : Int) * 5) * (1392724044741161217252179559866682626551123407417604324690328985292226206905 : Int) = (278560900277102597763596794486226570660448233949189719105895609437701372256 : Int) * 5 * 278544808948232243450435911973336525310224681483520864938065797058445241381 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH3)) = N3.frac (278560900277102597763596794486226570660448233949189719105895609437701372256) (1392724044741161217252179559866682626551123407417604324690328985292226206905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1392724044741161217252179559866682626551123407417604324690328985292226206905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1392724044741161217252179559866682626551123407417604324690328985292226206905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278560900277102597763596794486226570660448233949189719105895609437701372256 : Int) * 1392724044741161217252179559866682626551123407417604324690328985292226206905 = (278560900277102597763596794486226570660448233949189719105895609437701372256 : Int) * 1392724044741161217252179559866682626551123407417604324690328985292226206905 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH3)) = q11EdgeS003G009082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 2 3 q11EdgeS003G009082P01LogH3 q11EdgeS003G009082P01LogH2 q11EdgeS003G009082P01LogH3_exact hBridge32
theorem q11EdgeS003G009082P01LogH1_exact : hsum (q11EdgeS003G009082P01LogY ^ 2) 1 5 = q11EdgeS003G009082P01LogH1 := by
  have hBridge1 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt2 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge6 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge8 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogH1 = N3.frac (457194485191447940490403790966413556349141699566502282057924304007566623489542118130221063361501903) (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P01LogH2 = N3.frac (278560900277102597763596794486226570660448233949189719105895609437701372256) (1392724044741161217252179559866682626551123407417604324690328985292226206905) := rfl
  have hInt19 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1392724044741161217252179559866682626551123407417604324690328985292226206905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (398202198808068966025 : Int) * (278560900277102597763596794486226570660448233949189719105895609437701372256 : Int) * (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 : Int) = (22184712598459496432577112021568168053696464896251114447465853028220696619973199643925908320480 : Int) * 4923864517939897643648649 * 1392724044741161217252179559866682626551123407417604324690328985292226206905 := rfl
  have hBridge23 : ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH2) = N3.frac (22184712598459496432577112021568168053696464896251114447465853028220696619973199643925908320480) (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 + (22184712598459496432577112021568168053696464896251114447465853028220696619973199643925908320480 : Int) * 3) * (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 : Int) = (457194485191447940490403790966413556349141699566502282057924304007566623489542118130221063361501903 : Int) * 3 * 1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH2)) = N3.frac (457194485191447940490403790966413556349141699566502282057924304007566623489542118130221063361501903) (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (457194485191447940490403790966413556349141699566502282057924304007566623489542118130221063361501903 : Int) * 1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 = (457194485191447940490403790966413556349141699566502282057924304007566623489542118130221063361501903 : Int) * 1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH2)) = q11EdgeS003G009082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 1 4 q11EdgeS003G009082P01LogH2 q11EdgeS003G009082P01LogH1 q11EdgeS003G009082P01LogH2_exact hBridge32
theorem q11EdgeS003G009082P01LogH0_exact : hsum (q11EdgeS003G009082P01LogY ^ 2) 0 6 = q11EdgeS003G009082P01LogH0 := by
  have hBridge1 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt2 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge6 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge8 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P01LogH0 = N3.frac (6753345462587578866930377352164029834713495188252092015387673554479049785433366497118739075373849915414152576530412277388156) (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P01LogH1 = N3.frac (457194485191447940490403790966413556349141699566502282057924304007566623489542118130221063361501903) (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269) := rfl
  have hInt19 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (398202198808068966025 : Int) * (457194485191447940490403790966413556349141699566502282057924304007566623489542118130221063361501903 : Int) * (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 : Int) = (182055849286157695626837498915054745116195118162430862952396110961783039602086226672524454454623467330987647548279845575 : Int) * 4923864517939897643648649 * 1371516901436548442981913641563175964543264009304818092830430514463615208378766434791731412359544269 := rfl
  have hBridge23 : ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH1) = N3.frac (182055849286157695626837498915054745116195118162430862952396110961783039602086226672524454454623467330987647548279845575) (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 + (182055849286157695626837498915054745116195118162430862952396110961783039602086226672524454454623467330987647548279845575 : Int) * 1) * (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 : Int) = (6753345462587578866930377352164029834713495188252092015387673554479049785433366497118739075373849915414152576530412277388156 : Int) * 1 * 6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH1)) = N3.frac (6753345462587578866930377352164029834713495188252092015387673554479049785433366497118739075373849915414152576530412277388156) (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6753345462587578866930377352164029834713495188252092015387673554479049785433366497118739075373849915414152576530412277388156 : Int) * 6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 = (6753345462587578866930377352164029834713495188252092015387673554479049785433366497118739075373849915414152576530412277388156 : Int) * 6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P01LogY ^ 2) * q11EdgeS003G009082P01LogH1)) = q11EdgeS003G009082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 0 5 q11EdgeS003G009082P01LogH1 q11EdgeS003G009082P01LogH0 q11EdgeS003G009082P01LogH1_exact hBridge32
theorem q11EdgeS003G009082P01LogP0_exact : (q11EdgeS003G009082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P01LogP0 := by
  have hBridge1 : q11EdgeS003G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P01LogP1_exact : (q11EdgeS003G009082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P01LogP1 := by
  have hBridge1 : q11EdgeS003G009082P01LogP1 = N3.frac (398202198808068966025) (4923864517939897643648649) := rfl
  have hBridge2 : q11EdgeS003G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt4 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge8 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge10 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (398202198808068966025 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 1 * 4923864517939897643648649 := rfl
  have hBridge15 : (q11EdgeS003G009082P01LogP0 * (q11EdgeS003G009082P01LogY ^ 2)) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398202198808068966025 : Int) * 4923864517939897643648649 = (398202198808068966025 : Int) * 4923864517939897643648649 := rfl
  have hBridge19 : (q11EdgeS003G009082P01LogP0 * (q11EdgeS003G009082P01LogY ^ 2)) = q11EdgeS003G009082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 0 q11EdgeS003G009082P01LogP0 q11EdgeS003G009082P01LogP1 q11EdgeS003G009082P01LogP0_exact hBridge19
theorem q11EdgeS003G009082P01LogP2_exact : (q11EdgeS003G009082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P01LogP2 := by
  have hBridge1 : q11EdgeS003G009082P01LogP2 = N3.frac (158564991135580881466460099752712604300625) (24244441791027500604230394032711348781889359525201) := rfl
  have hBridge2 : q11EdgeS003G009082P01LogP1 = N3.frac (398202198808068966025) (4923864517939897643648649) := rfl
  have hBridge3 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt4 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge8 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge10 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge9.trans hBridge8
  have hInt11 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24244441791027500604230394032711348781889359525201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398202198808068966025 : Int) * (398202198808068966025 : Int) * (24244441791027500604230394032711348781889359525201 : Int) = (158564991135580881466460099752712604300625 : Int) * 4923864517939897643648649 * 4923864517939897643648649 := rfl
  have hBridge15 : (q11EdgeS003G009082P01LogP1 * (q11EdgeS003G009082P01LogY ^ 2)) = N3.frac (158564991135580881466460099752712604300625) (24244441791027500604230394032711348781889359525201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24244441791027500604230394032711348781889359525201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24244441791027500604230394032711348781889359525201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158564991135580881466460099752712604300625 : Int) * 24244441791027500604230394032711348781889359525201 = (158564991135580881466460099752712604300625 : Int) * 24244441791027500604230394032711348781889359525201 := rfl
  have hBridge19 : (q11EdgeS003G009082P01LogP1 * (q11EdgeS003G009082P01LogY ^ 2)) = q11EdgeS003G009082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 1 q11EdgeS003G009082P01LogP1 q11EdgeS003G009082P01LogP2 q11EdgeS003G009082P01LogP1_exact hBridge19
theorem q11EdgeS003G009082P01LogP3_exact : (q11EdgeS003G009082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P01LogP3 := by
  have hBridge1 : q11EdgeS003G009082P01LogP3 = N3.frac (63140928124170271441414008475189914018905960119941012011265625) (119376346692099532907329676560001367990096292064366084973456770167905103449) := rfl
  have hBridge2 : q11EdgeS003G009082P01LogP2 = N3.frac (158564991135580881466460099752712604300625) (24244441791027500604230394032711348781889359525201) := rfl
  have hBridge3 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt4 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge8 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge10 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge9.trans hBridge8
  have hInt11 : (24244441791027500604230394032711348781889359525201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119376346692099532907329676560001367990096292064366084973456770167905103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158564991135580881466460099752712604300625 : Int) * (398202198808068966025 : Int) * (119376346692099532907329676560001367990096292064366084973456770167905103449 : Int) = (63140928124170271441414008475189914018905960119941012011265625 : Int) * 24244441791027500604230394032711348781889359525201 * 4923864517939897643648649 := rfl
  have hBridge15 : (q11EdgeS003G009082P01LogP2 * (q11EdgeS003G009082P01LogY ^ 2)) = N3.frac (63140928124170271441414008475189914018905960119941012011265625) (119376346692099532907329676560001367990096292064366084973456770167905103449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119376346692099532907329676560001367990096292064366084973456770167905103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119376346692099532907329676560001367990096292064366084973456770167905103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63140928124170271441414008475189914018905960119941012011265625 : Int) * 119376346692099532907329676560001367990096292064366084973456770167905103449 = (63140928124170271441414008475189914018905960119941012011265625 : Int) * 119376346692099532907329676560001367990096292064366084973456770167905103449 := rfl
  have hBridge19 : (q11EdgeS003G009082P01LogP2 * (q11EdgeS003G009082P01LogY ^ 2)) = q11EdgeS003G009082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 2 q11EdgeS003G009082P01LogP2 q11EdgeS003G009082P01LogP3 q11EdgeS003G009082P01LogP2_exact hBridge19
theorem q11EdgeS003G009082P01LogP4_exact : (q11EdgeS003G009082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P01LogP4 := by
  have hBridge1 : q11EdgeS003G009082P01LogP4 = N3.frac (25142856413826843517384800457518256422256667561826846109060991196779269245375390625) (587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401) := rfl
  have hBridge2 : q11EdgeS003G009082P01LogP3 = N3.frac (63140928124170271441414008475189914018905960119941012011265625) (119376346692099532907329676560001367990096292064366084973456770167905103449) := rfl
  have hBridge3 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt4 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge8 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge10 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge9.trans hBridge8
  have hInt11 : (119376346692099532907329676560001367990096292064366084973456770167905103449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63140928124170271441414008475189914018905960119941012011265625 : Int) * (398202198808068966025 : Int) * (587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401 : Int) = (25142856413826843517384800457518256422256667561826846109060991196779269245375390625 : Int) * 119376346692099532907329676560001367990096292064366084973456770167905103449 * 4923864517939897643648649 := rfl
  have hBridge15 : (q11EdgeS003G009082P01LogP3 * (q11EdgeS003G009082P01LogY ^ 2)) = N3.frac (25142856413826843517384800457518256422256667561826846109060991196779269245375390625) (587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25142856413826843517384800457518256422256667561826846109060991196779269245375390625 : Int) * 587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401 = (25142856413826843517384800457518256422256667561826846109060991196779269245375390625 : Int) * 587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401 := rfl
  have hBridge19 : (q11EdgeS003G009082P01LogP3 * (q11EdgeS003G009082P01LogY ^ 2)) = q11EdgeS003G009082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 3 q11EdgeS003G009082P01LogP3 q11EdgeS003G009082P01LogP4 q11EdgeS003G009082P01LogP3_exact hBridge19
theorem q11EdgeS003G009082P01LogP5_exact : (q11EdgeS003G009082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P01LogP5 := by
  have hBridge1 : q11EdgeS003G009082P01LogP5 = N3.frac (10011940708301408665260775708457785150227945547968512169883411706051865074385333291249167665324228515625) (2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249) := rfl
  have hBridge2 : q11EdgeS003G009082P01LogP4 = N3.frac (25142856413826843517384800457518256422256667561826846109060991196779269245375390625) (587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401) := rfl
  have hBridge3 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt4 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge8 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge10 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge9.trans hBridge8
  have hInt11 : (587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25142856413826843517384800457518256422256667561826846109060991196779269245375390625 : Int) * (398202198808068966025 : Int) * (2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249 : Int) = (10011940708301408665260775708457785150227945547968512169883411706051865074385333291249167665324228515625 : Int) * 587792957758520761277962989241361127661398861130636325498755934770120803590899900625027748154090401 * 4923864517939897643648649 := rfl
  have hBridge15 : (q11EdgeS003G009082P01LogP4 * (q11EdgeS003G009082P01LogY ^ 2)) = N3.frac (10011940708301408665260775708457785150227945547968512169883411706051865074385333291249167665324228515625) (2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10011940708301408665260775708457785150227945547968512169883411706051865074385333291249167665324228515625 : Int) * 2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249 = (10011940708301408665260775708457785150227945547968512169883411706051865074385333291249167665324228515625 : Int) * 2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249 := rfl
  have hBridge19 : (q11EdgeS003G009082P01LogP4 * (q11EdgeS003G009082P01LogY ^ 2)) = q11EdgeS003G009082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 4 q11EdgeS003G009082P01LogP4 q11EdgeS003G009082P01LogP5 q11EdgeS003G009082P01LogP4_exact hBridge19
theorem q11EdgeS003G009082P01LogP6_exact : (q11EdgeS003G009082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P01LogP6 := by
  have hBridge1 : q11EdgeS003G009082P01LogP6 = N3.frac (3986776804381636353063812564481147600755447411931671232844241613464100216728385061219358715087361273536564926751914306640625) (14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601) := rfl
  have hBridge2 : q11EdgeS003G009082P01LogP5 = N3.frac (10011940708301408665260775708457785150227945547968512169883411706051865074385333291249167665324228515625) (2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249) := rfl
  have hBridge3 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hInt4 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge8 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge10 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge9.trans hBridge8
  have hInt11 : (2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10011940708301408665260775708457785150227945547968512169883411706051865074385333291249167665324228515625 : Int) * (398202198808068966025 : Int) * (14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601 : Int) = (3986776804381636353063812564481147600755447411931671232844241613464100216728385061219358715087361273536564926751914306640625 : Int) * 2894212888602125446814893077713620619986448139914541250510594782157752001025899033239457093251169410834352109521227427518249 * 4923864517939897643648649 := rfl
  have hBridge15 : (q11EdgeS003G009082P01LogP5 * (q11EdgeS003G009082P01LogY ^ 2)) = N3.frac (3986776804381636353063812564481147600755447411931671232844241613464100216728385061219358715087361273536564926751914306640625) (14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3986776804381636353063812564481147600755447411931671232844241613464100216728385061219358715087361273536564926751914306640625 : Int) * 14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601 = (3986776804381636353063812564481147600755447411931671232844241613464100216728385061219358715087361273536564926751914306640625 : Int) * 14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601 := rfl
  have hBridge19 : (q11EdgeS003G009082P01LogP5 * (q11EdgeS003G009082P01LogY ^ 2)) = q11EdgeS003G009082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01LogY ^ 2) 5 q11EdgeS003G009082P01LogP5 q11EdgeS003G009082P01LogP6 q11EdgeS003G009082P01LogP5_exact hBridge19
def q11EdgeS003G009082P01LogPositive : QI := ⟨((96501428381 : Rat) / 68719476736), ((1544022854097 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P01LogPositive_exact : logPos q11EdgeS003G009082P01LogArgument q11EdgeS003G009082P01LogK = q11EdgeS003G009082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P01LogArgument q11EdgeS003G009082P01LogK q11EdgeS003G009082P01LogDown q11EdgeS003G009082P01LogUp q11EdgeS003G009082P01LogY q11EdgeS003G009082P01LogH0 q11EdgeS003G009082P01LogP6 q11EdgeS003G009082P01LogPositive
    q11EdgeS003G009082P01LogDown_exact q11EdgeS003G009082P01LogUp_exact q11EdgeS003G009082P01LogY_exact q11EdgeS003G009082P01LogH0_exact q11EdgeS003G009082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P01LogDown = N3.frac (1119466632131) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P01LogUp = N3.frac (279866658033) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G009082P01LogY = N3.frac (19955004355) (2218978259907) := rfl
  have hBridge7 : q11EdgeS003G009082P01LogH0 = N3.frac (6753345462587578866930377352164029834713495188252092015387673554479049785433366497118739075373849915414152576530412277388156) (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581) := rfl
  have hBridge8 : q11EdgeS003G009082P01LogP6 = N3.frac (3986776804381636353063812564481147600755447411931671232844241613464100216728385061219358715087361273536564926751914306640625) (14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1119466632131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1119466632130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2218978259907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218978259906 rfl
  have hInt15 : (0 : Int) * 2218978259907 ≤ (19955004355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19955004355 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G009082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19955004355 : Int) * (6753345462587578866930377352164029834713495188252092015387673554479049785433366497118739075373849915414152576530412277388156 : Int) * (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 : Int) = (134763038116754625858501645544226584026057726658842041004921752792947768224584644012315533201193848315205796293298847785226121005419380 : Int) * 2218978259907 * 6753163406738292709234750514665114779968378993133929584524721158368088002393764410892066550919395291946821588882863997542581 := rfl
  have hBridge21 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0) = N3.frac (134763038116754625858501645544226584026057726658842041004921752792947768224584644012315533201193848315205796293298847785226121005419380) (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (134763038116754625858501645544226584026057726658842041004921752792947768224584644012315533201193848315205796293298847785226121005419380 : Int) * (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 : Int) = (269526076233509251717003291088453168052115453317684082009843505585895536449169288024631066402387696630411592586597695570452242010838760 : Int) * 1 * 14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) = N3.frac (269526076233509251717003291088453168052115453317684082009843505585895536449169288024631066402387696630411592586597695570452242010838760) (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31622020448049201824564099104153711032723098005466729937253134537026534270490514317772743627103014453270595450983325033572000221029182341057899783110753206569107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19955004355 : Int) * (3986776804381636353063812564481147600755447411931671232844241613464100216728385061219358715087361273536564926751914306640625 : Int) * (31622020448049201824564099104153711032723098005466729937253134537026534270490514317772743627103014453270595450983325033572000221029182341057899783110753206569107 : Int) = (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875 : Int) * 2218978259907 * 14250712149552343092569310260733539988341894446673184675902926922720507624217788202586986106814585989321207657072853586983666800150923224219391695601 := rfl
  have hBridge31 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) = N3.frac (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875) (31622020448049201824564099104153711032723098005466729937253134537026534270490514317772743627103014453270595450983325033572000221029182341057899783110753206569107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2218978259907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (19955004355 : Int) * (19955004355 : Int) * (4923864517939897643648649 : Int) = (398202198808068966025 : Int) * 2218978259907 * 2218978259907 := rfl
  have hBridge36 : (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) = N3.frac (398202198808068966025) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G009082P01LogY ^ 2) = (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogY) := pow_two q11EdgeS003G009082P01LogY
  have hBridge38 : (q11EdgeS003G009082P01LogY ^ 2) = N3.frac (398202198808068966025) (4923864517939897643648649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4923864517939897643648649 - (398202198808068966025 : Int) * 1) * (4923864517939897643648649 : Int) = (4923466315741089574682624 : Int) * 1 * 4923864517939897643648649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2)) = N3.frac (4923466315741089574682624) (4923864517939897643648649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31622020448049201824564099104153711032723098005466729937253134537026534270490514317772743627103014453270595450983325033572000221029182341057899783110753206569107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4923864517939897643648649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31619463115688149112908916963682209287959466714268958404688993910652900256870164048890151699626317593127317066580782500209388227936121238356051244945071807660032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4923466315741089574682624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875 : Int) * 4923864517939897643648649 * (31619463115688149112908916963682209287959466714268958404688993910652900256870164048890151699626317593127317066580782500209388227936121238356051244945071807660032 : Int) = (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875 : Int) * 31622020448049201824564099104153711032723098005466729937253134537026534270490514317772743627103014453270595450983325033572000221029182341057899783110753206569107 * (4923466315741089574682624 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))) = N3.frac (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875) (31619463115688149112908916963682209287959466714268958404688993910652900256870164048890151699626317593127317066580782500209388227936121238356051244945071807660032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (31619463115688149112908916963682209287959466714268958404688993910652900256870164048890151699626317593127317066580782500209388227936121238356051244945071807660032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875 : Int) * (15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016 : Int) = (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875 : Int) * 1 * 31619463115688149112908916963682209287959466714268958404688993910652900256870164048890151699626317593127317066580782500209388227936121238356051244945071807660032 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2)))) = N3.frac (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875) (15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G009082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G009082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G009082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G009082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((279866658033 : Int) * 1099511627776 - (1119466632131 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G009082P01LogUp - q11EdgeS003G009082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1119466632131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1119466632131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1119466632131 : Int) = (1 : Int) * 1099511627776 * (1119466632131 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G009082P01LogUp - q11EdgeS003G009082P01LogDown) / q11EdgeS003G009082P01LogDown) = N3.frac (1) (1119466632131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((269526076233509251717003291088453168052115453317684082009843505585895536449169288024631066402387696630411592586597695570452242010838760 : Int) * 15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016 - (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875 : Int) * 14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967) * (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) = (1990503836324321760406933663948422466089792460257962997235252141264405902973468687146306927647303174959586931409517515197082543067675900651974831718901492106235 : Int) * 14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 * 15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) = N3.frac (1990503836324321760406933663948422466089792460257962997235252141264405902973468687146306927647303174959586931409517515197082543067675900651974831718901492106235) (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G009082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1990503836324321760406933663948422466089792460257962997235252141264405902973468687146306927647303174959586931409517515197082543067675900651974831718901492106235 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112) * (52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 : Int) = (74104831601397176926148935341318390847250910964577687668131392567067710923554442954672175363866827674590580609700113684340943285103600886461252802447219944048473401133861972279 : Int) * 110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) + ((q11EdgeS003G009082P01LogK : Rat) * L2.lo)) = N3.frac (74104831601397176926148935341318390847250910964577687668131392567067710923554442954672175363866827674590580609700113684340943285103600886461252802447219944048473401133861972279) (52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((269526076233509251717003291088453168052115453317684082009843505585895536449169288024631066402387696630411592586597695570452242010838760 : Int) * 15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016 + (79556148493848536507414697317125018688472754395069978413835060433348346460971367748749244769875498418880499365074705993600477294921875 : Int) * 14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967) * (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) = (1990503836324321760406934777734501379969303564063725436985513779882967433953166480837152994524153628558735413898944293454060407394667011697858742125583621012485 : Int) * 14985122785151764834481751406606869079290660798667819770069733231620005287350359003108582792750358975940846419678678489317574311517599967 * 15809731557844074556454458481841104643979733357134479202344496955326450128435082024445075849813158796563658533290391250104694113968060619178025622472535903830016 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) = N3.frac (1990503836324321760406934777734501379969303564063725436985513779882967433953166480837152994524153628558735413898944293454060407394667011697858742125583621012485) (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1119466632131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1990503836324321760406934777734501379969303564063725436985513779882967433953166480837152994524153628558735413898944293454060407394667011697858742125583621012485 : Int) * 1119466632131 + (1 : Int) * 110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112) * (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) = (1990503836423179660882487439792662494183977741637368218182581340249157632536338037919034913621308995621935881396814608261989159942687748249822095193117464312837 : Int) * 110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 * 1119466632131 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) + ((q11EdgeS003G009082P01LogUp - q11EdgeS003G009082P01LogDown) / q11EdgeS003G009082P01LogDown)) = N3.frac (1990503836423179660882487439792662494183977741637368218182581340249157632536338037919034913621308995621935881396814608261989159942687748249822095193117464312837) (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G009082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1990503836423179660882487439792662494183977741637368218182581340249157632536338037919034913621308995621935881396814608261989159942687748249822095193117464312837 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112) * (52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 : Int) = (74104831601444316046583167107854177033414120736747363822250428986928853291106099824630718324878760509694845828379866661815536369601566377326632603753834257591361259865425303241 : Int) * 110668120904908521895181209372887732507858133499941354416411478687285150899045574171115530948692111575945609733032738750732858797776424334246179357307751326810112 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) + ((q11EdgeS003G009082P01LogUp - q11EdgeS003G009082P01LogDown) / q11EdgeS003G009082P01LogDown)) + ((q11EdgeS003G009082P01LogK : Rat) * L2.hi)) = N3.frac (74104831601444316046583167107854177033414120736747363822250428986928853291106099824630718324878760509694845828379866661815536369601566377326632603753834257591361259865425303241) (52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1544022854096 : Int) * 52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 ≤ (74104831601397176926148935341318390847250910964577687668131392567067710923554442954672175363866827674590580609700113684340943285103600886461252802447219944048473401133861972279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 787345077173930897214624296655994670745635947940801598840922683087407448385559170149404788845464494719496865319024031453433852272606281926835751717222552531581213789078421504 rfl
  have hInt114 : (74104831601397176926148935341318390847250910964577687668131392567067710923554442954672175363866827674590580609700113684340943285103600886461252802447219944048473401133861972279 : Int) * 1099511627776 < ((1544022854096 : Int)+1) * 52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51983327198802498992073900985673437105233469763014510374927062988568796250271273606452162931897768030126394006221397812424768012817012560315490678273427303468418786210921578495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) + ((q11EdgeS003G009082P01LogK : Rat) * L2.lo))) = N3.frac (1544022854096) 1099511627776 := root129_rdn_cert (1544022854096 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1544022854097 : Int)-1) * 52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 < (74104831601444316046583167107854177033414120736747363822250428986928853291106099824630718324878760509694845828379866661815536369601566377326632603753834257591361259865425303241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52617356117745004473024898400861739273976367430133982868992943120688136302316283869606580474318709765715294781991528051044182473941210501033791310678693694299913869050318422015 rfl
  have hInt118 : (74104831601444316046583167107854177033414120736747363822250428986928853291106099824630718324878760509694845828379866661815536369601566377326632603753834257591361259865425303241 : Int) * 1099511627776 ≤ (1544022854097 : Int) * 52770672275976429889288525282329431775979105710955311973767985671656203698656832776601567720743232524845890871540421843878201865089618842242326429990649856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153316158231425416263626881467692502002738280821329104775042550968067396340548906994987246424522759130596089548893792834019391148408341208535119311956161700086130949681577984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) + ((q11EdgeS003G009082P01LogUp - q11EdgeS003G009082P01LogDown) / q11EdgeS003G009082P01LogDown)) + ((q11EdgeS003G009082P01LogK : Rat) * L2.hi))) = N3.frac (1544022854097) 1099511627776 := root129_rup_cert (1544022854097 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G009082P01LogPositive.lo = N3.frac (96501428381) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G009082P01LogPositive.hi = N3.frac (1544022854097) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1544022854096 : Int) * 68719476736 = (96501428381 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) + ((q11EdgeS003G009082P01LogK : Rat) * L2.lo))) = q11EdgeS003G009082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1544022854097 : Int) * 1099511627776 = (1544022854097 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G009082P01LogY * q11EdgeS003G009082P01LogP6) / ((1 : Rat) - (q11EdgeS003G009082P01LogY ^ 2))))) + ((q11EdgeS003G009082P01LogUp - q11EdgeS003G009082P01LogDown) / q11EdgeS003G009082P01LogDown)) + ((q11EdgeS003G009082P01LogK : Rat) * L2.hi))) = q11EdgeS003G009082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G009082P01LogValue : QI := ⟨((96501428381 : Rat) / 68719476736), ((1544022854097 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P01LogValue_exact : logI q11EdgeS003G009082P01LogArgument = q11EdgeS003G009082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P01LogArgument q11EdgeS003G009082P01LogK q11EdgeS003G009082P01LogPositive q11EdgeS003G009082P01LogValue q11EdgeS003G009082P01LogK_exact q11EdgeS003G009082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P01LogArgument = N3.frac (25998152353042659033747125407030918811720129) (6383680851308715811963887572191404006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6383680851308715811963887572191404006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6383680851308715811963887572191404006249999 rfl
  have hInt7 : (0 : Int) * 6383680851308715811963887572191404006250000 < (25998152353042659033747125407030918811720129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25998152353042659033747125407030918811720128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P01LogPositive.lo = N3.frac (96501428381) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G009082P01LogPositive.hi = N3.frac (1544022854097) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G009082P01LogValue.lo = N3.frac (96501428381) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G009082P01LogValue.hi = N3.frac (1544022854097) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (96501428381 : Int) * 68719476736 = (96501428381 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G009082P01LogPositive.lo = q11EdgeS003G009082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1544022854097 : Int) * 1099511627776 = (1544022854097 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G009082P01LogPositive.hi = q11EdgeS003G009082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P01AtanMagnitude : Rat := ((5064532455947782542623 : Rat) / 590477227075000000000)
def q11EdgeS003G009082P01AtanReduced : Rat := ((590477227075000000000 : Rat) / 5064532455947782542623)
def q11EdgeS003G009082P01AtanRatio : Rat := ((590477227075000000000 : Rat) / 5064532455947782542623)
def q11EdgeS003G009082P01AtanDown : Rat := ((64096398113 : Rat) / 549755813888)
def q11EdgeS003G009082P01AtanUp : Rat := ((128192796227 : Rat) / 1099511627776)
def q11EdgeS003G009082P01AtanIndex : Nat := 0
theorem q11EdgeS003G009082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P01AtanArgument = q11EdgeS003G009082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P01AtanArgument = N3.frac (5064532455947782542623) (590477227075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (590477227075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590477227074999999999 rfl
  have hInt5 : (0 : Int) * 590477227075000000000 ≤ (5064532455947782542623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5064532455947782542623 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P01AtanMagnitude = N3.frac (5064532455947782542623) (590477227075000000000) := rfl
  have hInt8 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5064532455947782542623 : Int) * 590477227075000000000 = (5064532455947782542623 : Int) * 590477227075000000000 := rfl
  have hBridge11 : q11EdgeS003G009082P01AtanArgument = q11EdgeS003G009082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P01AtanMagnitude = q11EdgeS003G009082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P01AtanMagnitude = N3.frac (5064532455947782542623) (590477227075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (590477227075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590477227074999999999 rfl
  have hInt5 : (1 : Int) * 590477227075000000000 < (5064532455947782542623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4474055228872782542622 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (590477227075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 590477227075000000000 * (5064532455947782542623 : Int) = (590477227075000000000 : Int) * 1 * (5064532455947782542623 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P01AtanMagnitude) = N3.frac (590477227075000000000) (5064532455947782542623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P01AtanReduced = N3.frac (590477227075000000000) (5064532455947782542623) := rfl
  have hInt14 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (590477227075000000000 : Int) * 5064532455947782542623 = (590477227075000000000 : Int) * 5064532455947782542623 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P01AtanMagnitude) = q11EdgeS003G009082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P01AtanIndex_exact : atIdx q11EdgeS003G009082P01AtanReduced = q11EdgeS003G009082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P01AtanReduced = N3.frac (590477227075000000000) (5064532455947782542623) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5064532455947782542623 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5064532455947782542622 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (590477227075000000000 : Int) * 8 < (1 : Int) * 5064532455947782542623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340714639347782542622 rfl
  have hBridge13 : q11EdgeS003G009082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082P01AtanIndex]
theorem q11EdgeS003G009082P01AtanRatio_exact : (q11EdgeS003G009082P01AtanReduced - (q11EdgeS003G009082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P01AtanReduced * ((q11EdgeS003G009082P01AtanIndex : Rat) / 4)) = q11EdgeS003G009082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P01AtanReduced = N3.frac (590477227075000000000) (5064532455947782542623) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((590477227075000000000 : Int) * 1 - (0 : Int) * 5064532455947782542623) * (5064532455947782542623 : Int) = (590477227075000000000 : Int) * 5064532455947782542623 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082P01AtanReduced - ((q11EdgeS003G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (590477227075000000000) (5064532455947782542623) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (590477227075000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5064532455947782542623 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082P01AtanReduced * ((q11EdgeS003G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P01AtanReduced * ((q11EdgeS003G009082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (590477227075000000000 : Int) * 1 * (5064532455947782542623 : Int) = (590477227075000000000 : Int) * 5064532455947782542623 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P01AtanReduced - ((q11EdgeS003G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P01AtanReduced * ((q11EdgeS003G009082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (590477227075000000000) (5064532455947782542623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P01AtanRatio = N3.frac (590477227075000000000) (5064532455947782542623) := rfl
  have hInt35 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5064532455947782542623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (590477227075000000000 : Int) * 5064532455947782542623 = (590477227075000000000 : Int) * 5064532455947782542623 := rfl
  have hBridge38 : ((q11EdgeS003G009082P01AtanReduced - ((q11EdgeS003G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P01AtanReduced * ((q11EdgeS003G009082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P01AtanDown_exact : rdn q11EdgeS003G009082P01AtanRatio = q11EdgeS003G009082P01AtanDown := by
  have hBridge1 : q11EdgeS003G009082P01AtanRatio = N3.frac (590477227075000000000) (5064532455947782542623) := rfl
  have hInt2 : 0 < (5064532455947782542623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128192796226 : Int) * 5064532455947782542623 ≤ (590477227075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 614620052169601459202 rfl
  have hInt4 : (590477227075000000000 : Int) * 1099511627776 < ((128192796226 : Int)+1) * 5064532455947782542623 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4449912403778181083420 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P01AtanRatio) = N3.frac (128192796226) 1099511627776 := root129_rdn_cert (128192796226 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128192796226 : Int) * 549755813888 = (64096398113 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P01AtanRatio) = q11EdgeS003G009082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P01AtanUp_exact : rup q11EdgeS003G009082P01AtanRatio = q11EdgeS003G009082P01AtanUp := by
  have hBridge1 : q11EdgeS003G009082P01AtanRatio = N3.frac (590477227075000000000) (5064532455947782542623) := rfl
  have hInt2 : 0 < (5064532455947782542623 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128192796227 : Int)-1) * 5064532455947782542623 < (590477227075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614620052169601459201 rfl
  have hInt4 : (590477227075000000000 : Int) * 1099511627776 ≤ (128192796227 : Int) * 5064532455947782542623 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4449912403778181083421 rfl
  have hBridge5 : (rup q11EdgeS003G009082P01AtanRatio) = N3.frac (128192796227) 1099511627776 := root129_rup_cert (128192796227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P01AtanUp = N3.frac (128192796227) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128192796227 : Int) * 1099511627776 = (128192796227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P01AtanRatio) = q11EdgeS003G009082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P01AtanH0 : Rat := ((790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927 : Rat) / (315 * 2 ^ 390))
def q11EdgeS003G009082P01AtanH1 : Rat := ((869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257 : Rat) / (315 * 2 ^ 312))
def q11EdgeS003G009082P01AtanH2 : Rat := ((1722529380389430291153490860795230093529147391462005103330736970585678767 : Rat) / (315 * 2 ^ 234))
def q11EdgeS003G009082P01AtanH3 : Rat := ((813499634432376201433037360728931140794770038685 : Rat) / (63 * 2 ^ 156))
def q11EdgeS003G009082P01AtanH4 : Rat := ((298870079061880774617733 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G009082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P01AtanP1 : Rat := ((4108348251060189960769 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G009082P01AtanP2 : Rat := ((16878525351989321641109782361415373759071361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G009082P01AtanP3 : Rat := ((69342860110320406713704633249196821165547840874411588276461436609 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G009082P01AtanP4 : Rat := ((284884618057746254001507528032052213480160943179928992746355935715851715054637090392321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G009082P01AtanP5 : Rat := ((1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G009082P01AtanP6 : Rat := ((4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G009082P01AtanH6_exact : hsum (-q11EdgeS003G009082P01AtanDown ^ 2) 6 0 = q11EdgeS003G009082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge8 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (-4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P01AtanH5_exact : hsum (-q11EdgeS003G009082P01AtanDown ^ 2) 5 1 = q11EdgeS003G009082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge8 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (-4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4108348251060189960769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH6)) = q11EdgeS003G009082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P01AtanDown ^ 2) 5 0 q11EdgeS003G009082P01AtanH6 q11EdgeS003G009082P01AtanH5 q11EdgeS003G009082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67690bef90918c0f : q11EdgeS003G009082P01AtanH4 = N3.frac (298870079061880774617733) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanH4_exact : hsum (-q11EdgeS003G009082P01AtanDown ^ 2) 4 2 = q11EdgeS003G009082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge8 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (-4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P01AtanH4 = N3.frac (298870079061880774617733) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67690bef90918c0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4108348251060189960769 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-373486204641835450979 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH5) = N3.frac (-373486204641835450979) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-373486204641835450979 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (298870079061880774617733 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH5)) = N3.frac (298870079061880774617733) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (298870079061880774617733 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (298870079061880774617733 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH5)) = q11EdgeS003G009082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P01AtanDown ^ 2) 4 1 q11EdgeS003G009082P01AtanH5 q11EdgeS003G009082P01AtanH4 q11EdgeS003G009082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f2a35eefae6e0330 : q11EdgeS003G009082P01AtanH3 = N3.frac (813499634432376201433037360728931140794770038685) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanH3_exact : hsum (-q11EdgeS003G009082P01AtanDown ^ 2) 3 3 = q11EdgeS003G009082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge8 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (-4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P01AtanH3 = N3.frac (813499634432376201433037360728931140794770038685) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f2a35eefae6e0330
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P01AtanH4 = N3.frac (298870079061880774617733) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_67690bef90918c0f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-4108348251060189960769 : Int) * (298870079061880774617733 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1227862366608098579505051096282579680241716677 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH4) = N3.frac (-1227862366608098579505051096282579680241716677) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1227862366608098579505051096282579680241716677 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (813499634432376201433037360728931140794770038685 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH4)) = N3.frac (813499634432376201433037360728931140794770038685) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (813499634432376201433037360728931140794770038685 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (813499634432376201433037360728931140794770038685 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH4)) = q11EdgeS003G009082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P01AtanDown ^ 2) 3 2 q11EdgeS003G009082P01AtanH4 q11EdgeS003G009082P01AtanH3 q11EdgeS003G009082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4945c64d21550c5d : q11EdgeS003G009082P01AtanH2 = N3.frac (1722529380389430291153490860795230093529147391462005103330736970585678767) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanH2_exact : hsum (-q11EdgeS003G009082P01AtanDown ^ 2) 2 4 = q11EdgeS003G009082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge8 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (-4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P01AtanH2 = N3.frac (1722529380389430291153490860795230093529147391462005103330736970585678767) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4945c64d21550c5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P01AtanH3 = N3.frac (813499634432376201433037360728931140794770038685) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f2a35eefae6e0330
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-4108348251060189960769 : Int) * (813499634432376201433037360728931140794770038685 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-3342139800358356656013523299716064097706413904986461714043826762348765 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH3) = N3.frac (-3342139800358356656013523299716064097706413904986461714043826762348765) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-3342139800358356656013523299716064097706413904986461714043826762348765 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1722529380389430291153490860795230093529147391462005103330736970585678767 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH3)) = N3.frac (1722529380389430291153490860795230093529147391462005103330736970585678767) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1722529380389430291153490860795230093529147391462005103330736970585678767 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1722529380389430291153490860795230093529147391462005103330736970585678767 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH3)) = q11EdgeS003G009082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P01AtanDown ^ 2) 2 3 q11EdgeS003G009082P01AtanH3 q11EdgeS003G009082P01AtanH2 q11EdgeS003G009082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b78cdff28a3a202f : q11EdgeS003G009082P01AtanH1 = N3.frac (869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanH1_exact : hsum (-q11EdgeS003G009082P01AtanDown ^ 2) 1 5 = q11EdgeS003G009082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge8 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (-4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P01AtanH1 = N3.frac (869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b78cdff28a3a202f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P01AtanH2 = N3.frac (1722529380389430291153490860795230093529147391462005103330736970585678767) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4945c64d21550c5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4108348251060189960769 : Int) * (1722529380389430291153490860795230093529147391462005103330736970585678767 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-7076750567322708611375954637659356886561704042705988581472024280370266657543696428938966291823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH2) = N3.frac (-7076750567322708611375954637659356886561704042705988581472024280370266657543696428938966291823) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-7076750567322708611375954637659356886561704042705988581472024280370266657543696428938966291823 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH2)) = N3.frac (869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH2)) = q11EdgeS003G009082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P01AtanDown ^ 2) 1 4 q11EdgeS003G009082P01AtanH2 q11EdgeS003G009082P01AtanH1 q11EdgeS003G009082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_59d7b880777d6aaf : q11EdgeS003G009082P01AtanH0 = N3.frac (790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanH0_exact : hsum (-q11EdgeS003G009082P01AtanDown ^ 2) 0 6 = q11EdgeS003G009082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge8 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (-4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P01AtanH0 = N3.frac (790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_59d7b880777d6aaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P01AtanH1 = N3.frac (869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b78cdff28a3a202f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-4108348251060189960769 : Int) * (869011682134613067370957167033446002618453822705139874092119260177962042744672154166416577178257 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-3570202624448611320950702104079825409214188677843410097300778825911806564816641923449172825830741994856177549549799633 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH1) = N3.frac (-3570202624448611320950702104079825409214188677843410097300778825911806564816641923449172825830741994856177549549799633) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-3570202624448611320950702104079825409214188677843410097300778825911806564816641923449172825830741994856177549549799633 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH1)) = N3.frac (790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P01AtanDown ^ 2)) * q11EdgeS003G009082P01AtanH1)) = q11EdgeS003G009082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P01AtanDown ^ 2) 0 5 q11EdgeS003G009082P01AtanH1 q11EdgeS003G009082P01AtanH0 q11EdgeS003G009082P01AtanH1_exact hBridge33
theorem q11EdgeS003G009082P01AtanP0_exact : (q11EdgeS003G009082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_52b617d2fcd8c766 : q11EdgeS003G009082P01AtanP1 = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanP1_exact : (q11EdgeS003G009082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P01AtanP1 = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_52b617d2fcd8c766
  have hBridge2 : q11EdgeS003G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge10 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4108348251060189960769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P01AtanP0 * (q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4108348251060189960769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4108348251060189960769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P01AtanP0 * (q11EdgeS003G009082P01AtanDown ^ 2)) = q11EdgeS003G009082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01AtanDown ^ 2) 0 q11EdgeS003G009082P01AtanP0 q11EdgeS003G009082P01AtanP1 q11EdgeS003G009082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e46037578c9c96f6 : q11EdgeS003G009082P01AtanP2 = N3.frac (16878525351989321641109782361415373759071361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanP2_exact : (q11EdgeS003G009082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P01AtanP2 = N3.frac (16878525351989321641109782361415373759071361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e46037578c9c96f6
  have hBridge2 : q11EdgeS003G009082P01AtanP1 = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_52b617d2fcd8c766
  have hBridge3 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge10 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4108348251060189960769 : Int) * (4108348251060189960769 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16878525351989321641109782361415373759071361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P01AtanP1 * (q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (16878525351989321641109782361415373759071361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16878525351989321641109782361415373759071361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16878525351989321641109782361415373759071361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P01AtanP1 * (q11EdgeS003G009082P01AtanDown ^ 2)) = q11EdgeS003G009082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01AtanDown ^ 2) 1 q11EdgeS003G009082P01AtanP1 q11EdgeS003G009082P01AtanP2 q11EdgeS003G009082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_200782f9c8242f23 : q11EdgeS003G009082P01AtanP3 = N3.frac (69342860110320406713704633249196821165547840874411588276461436609) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanP3_exact : (q11EdgeS003G009082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P01AtanP3 = N3.frac (69342860110320406713704633249196821165547840874411588276461436609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_200782f9c8242f23
  have hBridge2 : q11EdgeS003G009082P01AtanP2 = N3.frac (16878525351989321641109782361415373759071361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e46037578c9c96f6
  have hBridge3 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge10 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16878525351989321641109782361415373759071361 : Int) * (4108348251060189960769 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (69342860110320406713704633249196821165547840874411588276461436609 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P01AtanP2 * (q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (69342860110320406713704633249196821165547840874411588276461436609) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69342860110320406713704633249196821165547840874411588276461436609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (69342860110320406713704633249196821165547840874411588276461436609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P01AtanP2 * (q11EdgeS003G009082P01AtanDown ^ 2)) = q11EdgeS003G009082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01AtanDown ^ 2) 2 q11EdgeS003G009082P01AtanP2 q11EdgeS003G009082P01AtanP3 q11EdgeS003G009082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_901a4ecb848d0e9a : q11EdgeS003G009082P01AtanP4 = N3.frac (284884618057746254001507528032052213480160943179928992746355935715851715054637090392321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanP4_exact : (q11EdgeS003G009082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P01AtanP4 = N3.frac (284884618057746254001507528032052213480160943179928992746355935715851715054637090392321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_901a4ecb848d0e9a
  have hBridge2 : q11EdgeS003G009082P01AtanP3 = N3.frac (69342860110320406713704633249196821165547840874411588276461436609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_200782f9c8242f23
  have hBridge3 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge10 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69342860110320406713704633249196821165547840874411588276461436609 : Int) * (4108348251060189960769 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (284884618057746254001507528032052213480160943179928992746355935715851715054637090392321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P01AtanP3 * (q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (284884618057746254001507528032052213480160943179928992746355935715851715054637090392321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284884618057746254001507528032052213480160943179928992746355935715851715054637090392321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (284884618057746254001507528032052213480160943179928992746355935715851715054637090392321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P01AtanP3 * (q11EdgeS003G009082P01AtanDown ^ 2)) = q11EdgeS003G009082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01AtanDown ^ 2) 3 q11EdgeS003G009082P01AtanP3 q11EdgeS003G009082P01AtanP4 q11EdgeS003G009082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_68f6f961c5f57a80 : q11EdgeS003G009082P01AtanP5 = N3.frac (1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanP5_exact : (q11EdgeS003G009082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P01AtanP5 = N3.frac (1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68f6f961c5f57a80
  have hBridge2 : q11EdgeS003G009082P01AtanP4 = N3.frac (284884618057746254001507528032052213480160943179928992746355935715851715054637090392321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_901a4ecb848d0e9a
  have hBridge3 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge10 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284884618057746254001507528032052213480160943179928992746355935715851715054637090392321 : Int) * (4108348251060189960769 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P01AtanP4 * (q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P01AtanP4 * (q11EdgeS003G009082P01AtanDown ^ 2)) = q11EdgeS003G009082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01AtanDown ^ 2) 4 q11EdgeS003G009082P01AtanP4 q11EdgeS003G009082P01AtanP5 q11EdgeS003G009082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8c1e4929e9c57a3f : q11EdgeS003G009082P01AtanP6 = N3.frac (4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanP6_exact : (q11EdgeS003G009082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P01AtanP6 = N3.frac (4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8c1e4929e9c57a3f
  have hBridge2 : q11EdgeS003G009082P01AtanP5 = N3.frac (1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68f6f961c5f57a80
  have hBridge3 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64096398113 : Int) * (64096398113 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4108348251060189960769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P01AtanDown ^ 2) = (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanDown) := pow_two q11EdgeS003G009082P01AtanDown
  have hBridge10 : (q11EdgeS003G009082P01AtanDown ^ 2) = N3.frac (4108348251060189960769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1170405222351492033613482500158722630571005224615702155783489059303296675858516060413580857342817107808854849 : Int) * (4108348251060189960769 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P01AtanP5 * (q11EdgeS003G009082P01AtanDown ^ 2)) = N3.frac (4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P01AtanP5 * (q11EdgeS003G009082P01AtanDown ^ 2)) = q11EdgeS003G009082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P01AtanDown ^ 2) 5 q11EdgeS003G009082P01AtanP5 q11EdgeS003G009082P01AtanP6 q11EdgeS003G009082P01AtanP5_exact hBridge19
def q11EdgeS003G009082P01AtanSeries : QI := ⟨((199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Rat) / (4095 * 2 ^ 507)), ((199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS003G009082P01AtanShifted : QI := ⟨((199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Rat) / (4095 * 2 ^ 507)), ((199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS003G009082P01AtanPositive : QI := ⟨((47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361 : Rat) / (78105926513671875 * 2 ^ 507)), ((47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS003G009082P01AtanValue : QI := ⟨((799746097973 : Rat) / 549755813888), ((399873048987 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_01fa6149285d4570 : q11EdgeS003G009082P01AtanSeries.lo = N3.frac (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aeb082b38a2c0270 : q11EdgeS003G009082P01AtanSeries.hi = N3.frac (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanSeries_exact : atser q11EdgeS003G009082P01AtanRatio = q11EdgeS003G009082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P01AtanRatio q11EdgeS003G009082P01AtanDown q11EdgeS003G009082P01AtanUp q11EdgeS003G009082P01AtanH0 q11EdgeS003G009082P01AtanP6 q11EdgeS003G009082P01AtanSeries
    q11EdgeS003G009082P01AtanDown_exact q11EdgeS003G009082P01AtanUp_exact q11EdgeS003G009082P01AtanH0_exact q11EdgeS003G009082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P01AtanDown = N3.frac (64096398113) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G009082P01AtanUp = N3.frac (128192796227) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082P01AtanH0 = N3.frac (790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_59d7b880777d6aaf
  have hBridge7 : q11EdgeS003G009082P01AtanP6 = N3.frac (4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8c1e4929e9c57a3f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (64096398113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64096398113 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (64096398113 : Int) * (790774242294864089598594746314815428901193355014739994728536816203681944348567124002662434872649157323805442735035610927 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (50685780651637531422138831225144649360965735423814919685303817133368707201395668821178089497547254842800603309701066091209164980751 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanH0) = N3.frac (50685780651637531422138831225144649360965735423814919685303817133368707201395668821178089497547254842800603309701066091209164980751) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64096398113 : Int) * (4808432248279465047953553066978006882694529997269003383388539957324331109734854521647837442982293037997660808504976115912125418881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (308203187685108250996299573313894482968442684872374843616415828066468357070996325291677965530900992573126303544672405467060024972583462971553 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanP6) = N3.frac (308203187685108250996299573313894482968442684872374843616415828066468357070996325291677965530900992573126303544672405467060024972583462971553) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (308203187685108250996299573313894482968442684872374843616415828066468357070996325291677965530900992573126303544672405467060024972583462971553 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (308203187685108250996299573313894482968442684872374843616415828066468357070996325291677965530900992573126303544672405467060024972583462971553 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanP6) / (13 : Rat)) = N3.frac (308203187685108250996299573313894482968442684872374843616415828066468357070996325291677965530900992573126303544672405467060024972583462971553) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((50685780651637531422138831225144649360965735423814919685303817133368707201395668821178089497547254842800603309701066091209164980751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (308203187685108250996299573313894482968442684872374843616415828066468357070996325291677965530900992573126303544672405467060024972583462971553 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanH0) - ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanP6) / (13 : Rat))) = N3.frac (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((50685780651637531422138831225144649360965735423814919685303817133368707201395668821178089497547254842800603309701066091209164980751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (308203187685108250996299573313894482968442684872374843616415828066468357070996325291677965530900992573126303544672405467060024972583462971553 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (199144883980633785669051206677613149138745413054814215639060541478570446687811257684737912804189972314033508641560954594594691014888782905057531827978698267 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanH0) + ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanP6) / (13 : Rat))) = N3.frac (199144883980633785669051206677613149138745413054814215639060541478570446687811257684737912804189972314033508641560954594594691014888782905057531827978698267) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((128192796227 : Int) * 549755813888 - (64096398113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G009082P01AtanUp - q11EdgeS003G009082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((199144883980633785669051206677613149138745413054814215639060541478570446687811257684737912804189972314033508641560954594594691014888782905057531827978698267 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanH0) + ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P01AtanUp - q11EdgeS003G009082P01AtanDown)) = N3.frac (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082P01AtanSeries.lo = N3.frac (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01fa6149285d4570
  have hBridge52 : q11EdgeS003G009082P01AtanSeries.hi = N3.frac (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aeb082b38a2c0270
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanH0) - ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanP6) / (13 : Rat))) = q11EdgeS003G009082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanH0) + ((q11EdgeS003G009082P01AtanDown * q11EdgeS003G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P01AtanUp - q11EdgeS003G009082P01AtanDown)) = q11EdgeS003G009082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3f8434d01e1e19c6 : q11EdgeS003G009082P01AtanShifted.lo = N3.frac (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e799e0c510c93016 : q11EdgeS003G009082P01AtanShifted.hi = N3.frac (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanShifted_exact : atanS q11EdgeS003G009082P01AtanReduced = q11EdgeS003G009082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P01AtanReduced q11EdgeS003G009082P01AtanRatio q11EdgeS003G009082P01AtanIndex q11EdgeS003G009082P01AtanSeries q11EdgeS003G009082P01AtanShifted
    q11EdgeS003G009082P01AtanIndex_exact q11EdgeS003G009082P01AtanRatio_exact q11EdgeS003G009082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P01AtanSeries.lo = N3.frac (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01fa6149285d4570
  have hBridge5 : q11EdgeS003G009082P01AtanSeries.hi = N3.frac (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aeb082b38a2c0270
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082P01AtanSeries.lo) = N3.frac (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082P01AtanSeries.hi) = N3.frac (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082P01AtanShifted.lo = N3.frac (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f8434d01e1e19c6
  have hBridge17 : q11EdgeS003G009082P01AtanShifted.hi = N3.frac (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e799e0c510c93016
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082P01AtanSeries.lo) = q11EdgeS003G009082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082P01AtanSeries.hi) = q11EdgeS003G009082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7bebdf8cba81819f : q11EdgeS003G009082P01AtanPositive.lo = N3.frac (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d21aca4a153f22c0 : q11EdgeS003G009082P01AtanPositive.hi = N3.frac (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P01AtanPositive_exact : atanP q11EdgeS003G009082P01AtanMagnitude = q11EdgeS003G009082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P01AtanMagnitude q11EdgeS003G009082P01AtanReduced q11EdgeS003G009082P01AtanShifted q11EdgeS003G009082P01AtanPositive
    q11EdgeS003G009082P01AtanReduced_exact q11EdgeS003G009082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P01AtanMagnitude = N3.frac (5064532455947782542623) (590477227075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (590477227075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590477227074999999999 rfl
  have hInt7 : (1 : Int) * 590477227075000000000 < (5064532455947782542623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4474055228872782542622 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P01AtanShifted.lo = N3.frac (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f8434d01e1e19c6
  have hBridge24 : q11EdgeS003G009082P01AtanShifted.hi = N3.frac (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e799e0c510c93016
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (199144883982194278871388119298158515429761406221567207508471315021388836305690395535136709217079700523511658009468607339094466420254610475907957307511078427 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P01AtanShifted.hi) = N3.frac (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (199144883980439617660809588479485480407557659530544096747590945327092104716129382619783185119256215195749041016239885023361547399444535089324804246306619877 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P01AtanShifted.lo) = N3.frac (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P01AtanPositive.lo = N3.frac (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bebdf8cba81819f
  have hBridge46 : q11EdgeS003G009082P01AtanPositive.hi = N3.frac (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d21aca4a153f22c0
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P01AtanShifted.hi) = q11EdgeS003G009082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P01AtanShifted.lo) = q11EdgeS003G009082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P01AtanValue_exact : atanI q11EdgeS003G009082P01AtanArgument = q11EdgeS003G009082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P01AtanArgument q11EdgeS003G009082P01AtanMagnitude q11EdgeS003G009082P01AtanPositive q11EdgeS003G009082P01AtanValue
    q11EdgeS003G009082P01AtanMagnitude_exact q11EdgeS003G009082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P01AtanArgument = N3.frac (5064532455947782542623) (590477227075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (590477227075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590477227074999999999 rfl
  have hInt7 : (0 : Int) * 590477227075000000000 ≤ (5064532455947782542623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5064532455947782542623 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P01AtanPositive.lo = N3.frac (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7bebdf8cba81819f
  have hBridge10 : q11EdgeS003G009082P01AtanPositive.hi = N3.frac (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d21aca4a153f22c0
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1599492195946 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26470391165380231067733516592210527808196527586670194727750560777693933134327087870591129335139282859791681840176902442989870623628812953500913565287431431109205752283136 rfl
  have hInt13 : (47607358912771916827774274186893751586814010851418974983047445319619044837940950852225064037787661299522257890134459894553191904875419559281271670514896160137281759881361 : Int) * 1099511627776 < ((1599492195946 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6255523237292378692286043487157193208227176462515230840936153461450763878068279078254063604495916172271015844155027466147689595012301999021987607755768568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P01AtanPositive.lo) = N3.frac (1599492195946) 1099511627776 := root129_rdn_cert (1599492195946 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1599492195948 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30542389613492109018834903351934780739822964759700020156557387173069908034861174360218885230412404416020399751529180166099152903660917148585112763780171564562749170122751 rfl
  have hInt17 : (47607358912805384334548364628098723732564711120135193599895623137317836261544749202232309512630512106735100664548454720503699313829497944075203815579439216398614527465327 : Int) * 1099511627776 ≤ (1599492195948 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2183524789180500741184656727432940276600739289485405412129327066074788977534192588626307709222794616042297932802749743038407314980197803937788409263028435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS003G009082P01AtanPositive.hi) = N3.frac (1599492195948) 1099511627776 := root129_rup_cert (1599492195948 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P01AtanValue.lo = N3.frac (799746097973) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G009082P01AtanValue.hi = N3.frac (399873048987) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1599492195946 : Int) * 549755813888 = (799746097973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P01AtanPositive.lo) = q11EdgeS003G009082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1599492195948 : Int) * 274877906944 = (399873048987 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P01AtanPositive.hi) = q11EdgeS003G009082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P01 : EV := ⟨⟨((-282661748333 : Rat) / 1099511627776), ((-141330874165 : Rat) / 549755813888)⟩, ⟨((96501428381 : Rat) / 137438953472), ((1544022854097 : Rat) / 2199023255552)⟩, ⟨((799746097973 : Rat) / 549755813888), ((399873048987 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G009082P01AtU_exact : edge q11EdgeS003G009082P01U q11EdgeS003G009082Y = q11EdgeS003G009082P01 := by
  refine q11Edge082_exact q11EdgeS003G009082P01U q11EdgeS003G009082Y q11EdgeS003G009082P01LogArgument q11EdgeS003G009082P01AtanArgument q11EdgeS003G009082P01LogValue q11EdgeS003G009082P01AtanValue q11EdgeS003G009082P01
    q11EdgeS003G009082P01LogArgument_exact q11EdgeS003G009082P01AtanArgument_exact q11EdgeS003G009082P01LogValue_exact q11EdgeS003G009082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P01U = N3.frac (5064532455947782542623) (2526594714493940322500) := rfl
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
  have hInt17 : 0 < (2526594714493940322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2526594714493940322499 rfl
  have hInt18 : (0 : Int) * 2526594714493940322500 ≤ (5064532455947782542623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5064532455947782542623 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P01LogValue.lo = N3.frac (96501428381) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G009082P01LogValue.hi = N3.frac (1544022854097) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (96501428381 : Int) * (137438953472 : Int) = (96501428381 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.lo) = N3.frac (96501428381) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1544022854097 : Int) * (2199023255552 : Int) = (1544022854097 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.hi) = N3.frac (1544022854097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P01AtanValue.lo = N3.frac (799746097973) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G009082P01AtanValue.hi = N3.frac (399873048987) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((96501428381 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-40937525091 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.lo) - (1 : Rat)) = N3.frac (-40937525091) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347252533407933788010022174720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5064532455947782542623 : Int) * (-40937525091 : Int) * (347252533407933788010022174720000 : Int) = (-207329424489546200024440839453693 : Int) * 2526594714493940322500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.lo) - (1 : Rat))) = N3.frac (-207329424489546200024440839453693) (347252533407933788010022174720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (799746097973 : Int) * (4340656667599172350125277184 : Int) = (1475724557172338494434296875 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P01AtanValue.lo) = N3.frac (1475724557172338494434296875) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347252533407933788010022174720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347252533407933788010022174720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-207329424489546200024440839453693 : Int) * 4340656667599172350125277184 + (1475724557172338494434296875 : Int) * 347252533407933788010022174720000) * (347252533407933788010022174720000 : Int) = (-89271459915759120469697089453693 : Int) * 347252533407933788010022174720000 * 4340656667599172350125277184 := rfl
  have hBridge57 : ((q11EdgeS003G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P01AtanValue.lo)) = N3.frac (-89271459915759120469697089453693) (347252533407933788010022174720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1544022854097 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-655000401455 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.hi) - (1 : Rat)) = N3.frac (-655000401455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2526594714493940322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1111208106905388121632070959104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5064532455947782542623 : Int) * (-655000401455 : Int) * (1111208106905388121632070959104000 : Int) = (-663454158365534933587021129743293 : Int) * 2526594714493940322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.hi) - (1 : Rat))) = N3.frac (-663454158365534933587021129743293) (1111208106905388121632070959104000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (399873048987 : Int) * (2170328333799586175062638592 : Int) = (737862278587091867884453125 : Int) * 1010637885797576129 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P01AtanValue.hi) = N3.frac (737862278587091867884453125) (2170328333799586175062638592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1111208106905388121632070959104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2170328333799586175062638592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1111208106905388121632070959104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-663454158365534933587021129743293 : Int) * 2170328333799586175062638592 + (737862278587091867884453125 : Int) * 1111208106905388121632070959104000) * (1111208106905388121632070959104000 : Int) = (-285668671728943897230181129743293 : Int) * 1111208106905388121632070959104000 * 2170328333799586175062638592 := rfl
  have hBridge77 : ((q11EdgeS003G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P01AtanValue.hi)) = N3.frac (-285668671728943897230181129743293) (1111208106905388121632070959104000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347252533407933788010022174720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-282661748333 : Int) * 347252533407933788010022174720000 ≤ (-89271459915759120469697089453693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233808829661532325574521737183232 rfl
  have hInt80 : (-89271459915759120469697089453693 : Int) * 1099511627776 < ((-282661748333 : Int)+1) * 347252533407933788010022174720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113443703746401462435500437536767 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P01AtanValue.lo))) = N3.frac (-282661748333) 1099511627776 := root129_rdn_cert (-282661748333 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1111208106905388121632070959104000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-282661748330 : Int)-1) * 1111208106905388121632070959104000 < (-285668671728943897230181129743293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158863767703546701221905806917631 rfl
  have hInt84 : (-285668671728943897230181129743293 : Int) * 1099511627776 ≤ (-282661748330 : Int) * 1111208106905388121632070959104000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 952344339201841420410165152186368 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P01AtanValue.hi))) = N3.frac (-282661748330) 1099511627776 := root129_rup_cert (-282661748330 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P01.g.lo = N3.frac (-282661748333) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-282661748333 : Int) * 1099511627776 = (-282661748333 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P01AtanValue.lo))) = q11EdgeS003G009082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P01.g.hi = N3.frac (-141330874165) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-282661748330 : Int) * 549755813888 = (-141330874165 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P01AtanValue.hi))) = q11EdgeS003G009082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P01.l.lo = N3.frac (96501428381) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (96501428381 : Int) * 137438953472 = (96501428381 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.lo) = q11EdgeS003G009082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P01.l.hi = N3.frac (1544022854097) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1544022854097 : Int) * 2199023255552 = (1544022854097 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P01LogValue.hi) = q11EdgeS003G009082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P01.a.lo = N3.frac (799746097973) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (799746097973 : Int) * 549755813888 = (799746097973 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G009082P01AtanValue.lo = q11EdgeS003G009082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P01.a.hi = N3.frac (399873048987) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (399873048987 : Int) * 274877906944 = (399873048987 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G009082P01AtanValue.hi = q11EdgeS003G009082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P01_exact : edge (q11EdgeS003G009082X - pinnedEdge 1) q11EdgeS003G009082Y = q11EdgeS003G009082P01 := by
  rw [q11EdgeS003G009082P01U_exact]
  exact q11EdgeS003G009082P01AtU_exact

end Li2Lean.P0.Q11Data
end
