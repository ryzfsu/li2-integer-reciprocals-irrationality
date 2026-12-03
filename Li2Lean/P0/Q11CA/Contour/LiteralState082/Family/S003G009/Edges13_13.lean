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
def q11EdgeS003G009082F04U : Rat := ((34763363378211483229621 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082F04LogArgument : Rat := ((1209886086788352032055602897595886928611803641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082F04AtanArgument : Rat := ((34763363378211483229621 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082F04U_exact : q11EdgeS003G009082X + frequencyEdge 4 = q11EdgeS003G009082F04U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 2 + (9 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (34763363378211483229621 : Int) * 5053189428987880645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G009082X + frequencyEdge 4) = N3.frac (34763363378211483229621) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082F04U = N3.frac (34763363378211483229621) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34763363378211483229621 : Int) * 5053189428987880645000 = (34763363378211483229621 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X + frequencyEdge 4) = q11EdgeS003G009082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082F04LogArgument_exact : q11EdgeS003G009082F04U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082F04LogArgument := by
  have hBridge1 : q11EdgeS003G009082F04U = N3.frac (34763363378211483229621) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34763363378211483229621 : Int) * (34763363378211483229621 : Int) * (25534723405234863247855550288765616025000000 : Int) = (1208491433365575307603380397595886928611803641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082F04U * q11EdgeS003G009082F04U) = N3.frac (1208491433365575307603380397595886928611803641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04U ^ 2) = (q11EdgeS003G009082F04U * q11EdgeS003G009082F04U) := pow_two q11EdgeS003G009082F04U
  have hBridge8 : (q11EdgeS003G009082F04U ^ 2) = N3.frac (1208491433365575307603380397595886928611803641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1208491433365575307603380397595886928611803641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (1209886086788352032055602897595886928611803641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082F04U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (1209886086788352032055602897595886928611803641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082F04LogArgument = N3.frac (1209886086788352032055602897595886928611803641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1209886086788352032055602897595886928611803641 : Int) * 25534723405234863247855550288765616025000000 = (1209886086788352032055602897595886928611803641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082F04U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082F04AtanArgument_exact : q11EdgeS003G009082F04U / q11EdgeS003G009082Y = q11EdgeS003G009082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G009082F04U = N3.frac (34763363378211483229621) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34763363378211483229621 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (34763363378211483229621 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082F04U / q11EdgeS003G009082Y) = N3.frac (34763363378211483229621) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082F04AtanArgument = N3.frac (34763363378211483229621) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34763363378211483229621 : Int) * 1180954454150000000000 = (34763363378211483229621 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082F04U / q11EdgeS003G009082Y) = q11EdgeS003G009082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082F04LogK : Int := 6
def q11EdgeS003G009082F04LogDown : Rat := ((814016442187 : Rat) / 1099511627776)
def q11EdgeS003G009082F04LogUp : Rat := ((203504110547 : Rat) / 274877906944)
def q11EdgeS003G009082F04LogY : Rat := ((-285495185589 : Rat) / 1913528069963)
theorem q11EdgeS003G009082F04LogK_exact : logRed q11EdgeS003G009082F04LogArgument = q11EdgeS003G009082F04LogK := by
  have hBridge1 : q11EdgeS003G009082F04LogArgument = N3.frac (1209886086788352032055602897595886928611803641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1961193089198860803813600845483366374338039 : Int) * 1209886086788352032055602897595886928611803641 + (92925237311978018963207158446290963264178769 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082F04LogArgument.num = (1209886086788352032055602897595886928611803641 : Int) ∧ q11EdgeS003G009082F04LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-1961193089198860803813600845483366374338039) (92925237311978018963207158446290963264178769) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1209886086788352032055602897595886928611803641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1209886086788352032055602897595886928611803641 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1209886086788352032055602897595886928611803641 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (817111148967515623931377609240499712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1209886086788352032055602897595886928611803641 : Int) * 1 * (817111148967515623931377609240499712800000000 : Int) = (1209886086788352032055602897595886928611803641 : Int) * 25534723405234863247855550288765616025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082F04LogArgument / pow2z (5 : Int)) = N3.frac (1209886086788352032055602897595886928611803641) (817111148967515623931377609240499712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (817111148967515623931377609240499712800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817111148967515623931377609240499712799999999 rfl
  have hInt41 : (4 : Int) * 817111148967515623931377609240499712800000000 < (1209886086788352032055602897595886928611803641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361213664494993600441298255825661934635410922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G009082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G009082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1209886086788352032055602897595886928611803641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G009082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G009082F04LogDown_exact : rdn (q11EdgeS003G009082F04LogArgument / pow2z q11EdgeS003G009082F04LogK) = q11EdgeS003G009082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogArgument = N3.frac (1209886086788352032055602897595886928611803641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1634222297935031247862755218480999425600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1209886086788352032055602897595886928611803641 : Int) * 1 * (1634222297935031247862755218480999425600000000 : Int) = (1209886086788352032055602897595886928611803641 : Int) * 25534723405234863247855550288765616025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F04LogArgument / pow2z q11EdgeS003G009082F04LogK) = N3.frac (1209886086788352032055602897595886928611803641) (1634222297935031247862755218480999425600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1634222297935031247862755218480999425600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814016442187 : Int) * 1634222297935031247862755218480999425600000000 ≤ (1209886086788352032055602897595886928611803641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458097504062322661544851033502721535993532416 rfl
  have hInt18 : (1209886086788352032055602897595886928611803641 : Int) * 1099511627776 < ((814016442187 : Int)+1) * 1634222297935031247862755218480999425600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176124793872708586317904184978277889606467583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082F04LogArgument / pow2z q11EdgeS003G009082F04LogK)) = N3.frac (814016442187) 1099511627776 := root129_rdn_cert (814016442187 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F04LogDown = N3.frac (814016442187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814016442187 : Int) * 1099511627776 = (814016442187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082F04LogArgument / pow2z q11EdgeS003G009082F04LogK)) = q11EdgeS003G009082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F04LogUp_exact : rup (q11EdgeS003G009082F04LogArgument / pow2z q11EdgeS003G009082F04LogK) = q11EdgeS003G009082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G009082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G009082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogArgument = N3.frac (1209886086788352032055602897595886928611803641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1634222297935031247862755218480999425600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1209886086788352032055602897595886928611803641 : Int) * 1 * (1634222297935031247862755218480999425600000000 : Int) = (1209886086788352032055602897595886928611803641 : Int) * 25534723405234863247855550288765616025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F04LogArgument / pow2z q11EdgeS003G009082F04LogK) = N3.frac (1209886086788352032055602897595886928611803641) (1634222297935031247862755218480999425600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1634222297935031247862755218480999425600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814016442188 : Int)-1) * 1634222297935031247862755218480999425600000000 < (1209886086788352032055602897595886928611803641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458097504062322661544851033502721535993532415 rfl
  have hInt18 : (1209886086788352032055602897595886928611803641 : Int) * 1099511627776 ≤ (814016442188 : Int) * 1634222297935031247862755218480999425600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1176124793872708586317904184978277889606467584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082F04LogArgument / pow2z q11EdgeS003G009082F04LogK)) = N3.frac (814016442188) 1099511627776 := root129_rup_cert (814016442188 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082F04LogUp = N3.frac (203504110547) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814016442188 : Int) * 274877906944 = (203504110547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082F04LogArgument / pow2z q11EdgeS003G009082F04LogK)) = q11EdgeS003G009082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082F04LogY_exact : logCoordinate q11EdgeS003G009082F04LogDown = q11EdgeS003G009082F04LogY := by
  have hBridge1 : q11EdgeS003G009082F04LogDown = N3.frac (814016442187) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((814016442187 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-285495185589 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082F04LogDown - (1 : Rat)) = N3.frac (-285495185589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((814016442187 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1913528069963 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082F04LogDown + (1 : Rat)) = N3.frac (1913528069963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-285495185589 : Int) * 1099511627776 * (1913528069963 : Int) = (-285495185589 : Int) * 1099511627776 * (1913528069963 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082F04LogDown - (1 : Rat)) / (q11EdgeS003G009082F04LogDown + (1 : Rat))) = N3.frac (-285495185589) (1913528069963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082F04LogDown = ((q11EdgeS003G009082F04LogDown - (1 : Rat)) / (q11EdgeS003G009082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082F04LogDown = N3.frac (-285495185589) (1913528069963) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt23 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-285495185589 : Int) * 1913528069963 = (-285495185589 : Int) * 1913528069963 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082F04LogDown = q11EdgeS003G009082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082F04LogH0 : Rat := ((255307224189285100189510711506595174470686019513731183055761654994620390587778693674569188656343031928755790409727203183285548 : Rat) / 253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865)
def q11EdgeS003G009082F04LogH1 : Rat := ((70144579323435971826463763774404391608939603861002761768490572819382123430210925180015557853903213569 : Rat) / 207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755)
def q11EdgeS003G009082F04LogH2 : Rat := ((3841232221848295190890291170763195929036986305990572911405338166291458556768 : Rat) / 18900345958281746599132290890687565702337494042619475960581745887783697767465)
def q11EdgeS003G009082F04LogH3 : Rat := ((150079512794963235790366543495518756141851197170055 : Rat) / 1032357398739668680094839792354611718968204793630397)
def q11EdgeS003G009082F04LogH4 : Rat := ((41011053928850040030527348 : Rat) / 362497377779096058459315531)
def q11EdgeS003G009082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F04LogP1 : Rat := ((81507500994497553276921 : Rat) / 3661589674536323822821369)
def q11EdgeS003G009082F04LogP2 : Rat := ((6643472718368019636462660288782322825311240241 : Rat) / 13407238944671021819413503796813139207379283034161)
def q11EdgeS003G009082F04LogP3 : Rat := ((541492859199298724197951074049180776497225663201272002177644231777961 : Rat) / 49091807683848692465278677638149521304772711799011625871640898409827786409)
def q11EdgeS003G009082F04LogP4 : Rat := ((44135729759700164353191361761276834899600514001281700868349717754079460130282472137617738081 : Rat) / 179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921)
def q11EdgeS003G009082F04LogP5 : Rat := ((3597393037281636404130946802489837845756876448491722482576178934841330937405949655061295705026579737770657440128601 : Rat) / 658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849)
def q11EdgeS003G009082F04LogP6 : Rat := ((293214516563831552961721999524954179530692571589732517281766437201451149767943548838517863794499576063914278405247932979825928791205317521 : Rat) / 2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281)
theorem q11EdgeS003G009082F04LogH6_exact : hsum (q11EdgeS003G009082F04LogY ^ 2) 6 0 = q11EdgeS003G009082F04LogH6 := by
  have hBridge1 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt2 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge6 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge8 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082F04LogH5_exact : hsum (q11EdgeS003G009082F04LogY ^ 2) 5 1 = q11EdgeS003G009082F04LogH5 := by
  have hBridge1 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt2 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge6 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge8 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81507500994497553276921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3661589674536323822821369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH6)) = q11EdgeS003G009082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 5 0 q11EdgeS003G009082F04LogH6 q11EdgeS003G009082F04LogH5 q11EdgeS003G009082F04LogH6_exact hBridge32
theorem q11EdgeS003G009082F04LogH4_exact : hsum (q11EdgeS003G009082F04LogY ^ 2) 4 2 = q11EdgeS003G009082F04LogH4 := by
  have hBridge1 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt2 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge6 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge8 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogH4 = N3.frac (41011053928850040030527348) (362497377779096058459315531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40277486419899562051035059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81507500994497553276921 : Int) * (1 : Int) * (40277486419899562051035059 : Int) = (81507500994497553276921 : Int) * 3661589674536323822821369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH5) = N3.frac (81507500994497553276921) (40277486419899562051035059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40277486419899562051035059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (362497377779096058459315531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40277486419899562051035059 + (81507500994497553276921 : Int) * 9) * (362497377779096058459315531 : Int) = (41011053928850040030527348 : Int) * 9 * 40277486419899562051035059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH5)) = N3.frac (41011053928850040030527348) (362497377779096058459315531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (362497377779096058459315531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (362497377779096058459315531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41011053928850040030527348 : Int) * 362497377779096058459315531 = (41011053928850040030527348 : Int) * 362497377779096058459315531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH5)) = q11EdgeS003G009082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 4 1 q11EdgeS003G009082F04LogH5 q11EdgeS003G009082F04LogH4 q11EdgeS003G009082F04LogH5_exact hBridge32
theorem q11EdgeS003G009082F04LogH3_exact : hsum (q11EdgeS003G009082F04LogY ^ 2) 3 3 = q11EdgeS003G009082F04LogH3 := by
  have hBridge1 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt2 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge6 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge8 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogH3 = N3.frac (150079512794963235790366543495518756141851197170055) (1032357398739668680094839792354611718968204793630397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F04LogH4 = N3.frac (41011053928850040030527348) (362497377779096058459315531) := rfl
  have hInt19 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (362497377779096058459315531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147479628391381240013548541764944531281172113375771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81507500994497553276921 : Int) * (41011053928850040030527348 : Int) * (147479628391381240013548541764944531281172113375771 : Int) = (371412057654570825259714532939174980097011970612 : Int) * 3661589674536323822821369 * 362497377779096058459315531 := rfl
  have hBridge23 : ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH4) = N3.frac (371412057654570825259714532939174980097011970612) (147479628391381240013548541764944531281172113375771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147479628391381240013548541764944531281172113375771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1032357398739668680094839792354611718968204793630397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147479628391381240013548541764944531281172113375771 + (371412057654570825259714532939174980097011970612 : Int) * 7) * (1032357398739668680094839792354611718968204793630397 : Int) = (150079512794963235790366543495518756141851197170055 : Int) * 7 * 147479628391381240013548541764944531281172113375771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH4)) = N3.frac (150079512794963235790366543495518756141851197170055) (1032357398739668680094839792354611718968204793630397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1032357398739668680094839792354611718968204793630397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1032357398739668680094839792354611718968204793630397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150079512794963235790366543495518756141851197170055 : Int) * 1032357398739668680094839792354611718968204793630397 = (150079512794963235790366543495518756141851197170055 : Int) * 1032357398739668680094839792354611718968204793630397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH4)) = q11EdgeS003G009082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 3 2 q11EdgeS003G009082F04LogH4 q11EdgeS003G009082F04LogH3 q11EdgeS003G009082F04LogH4_exact hBridge32
theorem q11EdgeS003G009082F04LogH2_exact : hsum (q11EdgeS003G009082F04LogY ^ 2) 2 4 = q11EdgeS003G009082F04LogH2 := by
  have hBridge1 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt2 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge6 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge8 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogH2 = N3.frac (3841232221848295190890291170763195929036986305990572911405338166291458556768) (18900345958281746599132290890687565702337494042619475960581745887783697767465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F04LogH3 = N3.frac (150079512794963235790366543495518756141851197170055) (1032357398739668680094839792354611718968204793630397) := rfl
  have hInt19 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1032357398739668680094839792354611718968204793630397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3780069191656349319826458178137513140467498808523895192116349177556739553493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81507500994497553276921 : Int) * (150079512794963235790366543495518756141851197170055 : Int) * (3780069191656349319826458178137513140467498808523895192116349177556739553493 : Int) = (12232606038389174212766598525136557713897499493335543857797797746943800655 : Int) * 3661589674536323822821369 * 1032357398739668680094839792354611718968204793630397 := rfl
  have hBridge23 : ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH3) = N3.frac (12232606038389174212766598525136557713897499493335543857797797746943800655) (3780069191656349319826458178137513140467498808523895192116349177556739553493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3780069191656349319826458178137513140467498808523895192116349177556739553493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18900345958281746599132290890687565702337494042619475960581745887783697767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3780069191656349319826458178137513140467498808523895192116349177556739553493 + (12232606038389174212766598525136557713897499493335543857797797746943800655 : Int) * 5) * (18900345958281746599132290890687565702337494042619475960581745887783697767465 : Int) = (3841232221848295190890291170763195929036986305990572911405338166291458556768 : Int) * 5 * 3780069191656349319826458178137513140467498808523895192116349177556739553493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH3)) = N3.frac (3841232221848295190890291170763195929036986305990572911405338166291458556768) (18900345958281746599132290890687565702337494042619475960581745887783697767465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18900345958281746599132290890687565702337494042619475960581745887783697767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18900345958281746599132290890687565702337494042619475960581745887783697767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3841232221848295190890291170763195929036986305990572911405338166291458556768 : Int) * 18900345958281746599132290890687565702337494042619475960581745887783697767465 = (3841232221848295190890291170763195929036986305990572911405338166291458556768 : Int) * 18900345958281746599132290890687565702337494042619475960581745887783697767465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH3)) = q11EdgeS003G009082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 2 3 q11EdgeS003G009082F04LogH3 q11EdgeS003G009082F04LogH2 q11EdgeS003G009082F04LogH3_exact hBridge32
theorem q11EdgeS003G009082F04LogH1_exact : hsum (q11EdgeS003G009082F04LogY ^ 2) 1 5 = q11EdgeS003G009082F04LogH1 := by
  have hBridge1 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt2 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge6 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge8 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogH1 = N3.frac (70144579323435971826463763774404391608939603861002761768490572819382123430210925180015557853903213569) (207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F04LogH2 = N3.frac (3841232221848295190890291170763195929036986305990572911405338166291458556768) (18900345958281746599132290890687565702337494042619475960581745887783697767465) := rfl
  have hInt19 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18900345958281746599132290890687565702337494042619475960581745887783697767465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69205311606008783927059490833595905392367555931438903380760505158709390139122701090452704102794959585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81507500994497553276921 : Int) * (3841232221848295190890291170763195929036986305990572911405338166291458556768 : Int) * (69205311606008783927059490833595905392367555931438903380760505158709390139122701090452704102794959585 : Int) = (313089239142395966468090980269495405524015976521286129243355886890911097029408029854284583702751328 : Int) * 3661589674536323822821369 * 18900345958281746599132290890687565702337494042619475960581745887783697767465 := rfl
  have hBridge23 : ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH2) = N3.frac (313089239142395966468090980269495405524015976521286129243355886890911097029408029854284583702751328) (69205311606008783927059490833595905392367555931438903380760505158709390139122701090452704102794959585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69205311606008783927059490833595905392367555931438903380760505158709390139122701090452704102794959585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69205311606008783927059490833595905392367555931438903380760505158709390139122701090452704102794959585 + (313089239142395966468090980269495405524015976521286129243355886890911097029408029854284583702751328 : Int) * 3) * (207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755 : Int) = (70144579323435971826463763774404391608939603861002761768490572819382123430210925180015557853903213569 : Int) * 3 * 69205311606008783927059490833595905392367555931438903380760505158709390139122701090452704102794959585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH2)) = N3.frac (70144579323435971826463763774404391608939603861002761768490572819382123430210925180015557853903213569) (207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70144579323435971826463763774404391608939603861002761768490572819382123430210925180015557853903213569 : Int) * 207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755 = (70144579323435971826463763774404391608939603861002761768490572819382123430210925180015557853903213569 : Int) * 207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH2)) = q11EdgeS003G009082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 1 4 q11EdgeS003G009082F04LogH2 q11EdgeS003G009082F04LogH1 q11EdgeS003G009082F04LogH2_exact hBridge32
theorem q11EdgeS003G009082F04LogH0_exact : hsum (q11EdgeS003G009082F04LogY ^ 2) 0 6 = q11EdgeS003G009082F04LogH0 := by
  have hBridge1 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt2 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge6 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge8 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082F04LogH0 = N3.frac (255307224189285100189510711506595174470686019513731183055761654994620390587778693674569188656343031928755790409727203183285548) (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082F04LogH1 = N3.frac (70144579323435971826463763774404391608939603861002761768490572819382123430210925180015557853903213569) (207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755) := rfl
  have hInt19 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (81507500994497553276921 : Int) * (70144579323435971826463763774404391608939603861002761768490572819382123430210925180015557853903213569 : Int) * (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 : Int) = (1905769789654523328813823936754210806679009392472230032713669369958120463207975874371655483195337526462344396555876153913683 : Int) * 3661589674536323822821369 * 207615934818026351781178472500787716177102667794316710142281515476128170417368103271358112308384878755 := rfl
  have hBridge23 : ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH1) = N3.frac (1905769789654523328813823936754210806679009392472230032713669369958120463207975874371655483195337526462344396555876153913683) (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 + (1905769789654523328813823936754210806679009392472230032713669369958120463207975874371655483195337526462344396555876153913683 : Int) * 1) * (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 : Int) = (255307224189285100189510711506595174470686019513731183055761654994620390587778693674569188656343031928755790409727203183285548 : Int) * 1 * 253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH1)) = N3.frac (255307224189285100189510711506595174470686019513731183055761654994620390587778693674569188656343031928755790409727203183285548) (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255307224189285100189510711506595174470686019513731183055761654994620390587778693674569188656343031928755790409727203183285548 : Int) * 253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 = (255307224189285100189510711506595174470686019513731183055761654994620390587778693674569188656343031928755790409727203183285548 : Int) * 253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082F04LogY ^ 2) * q11EdgeS003G009082F04LogH1)) = q11EdgeS003G009082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 0 5 q11EdgeS003G009082F04LogH1 q11EdgeS003G009082F04LogH0 q11EdgeS003G009082F04LogH1_exact hBridge32
theorem q11EdgeS003G009082F04LogP0_exact : (q11EdgeS003G009082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F04LogP0 := by
  have hBridge1 : q11EdgeS003G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082F04LogP1_exact : (q11EdgeS003G009082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F04LogP1 := by
  have hBridge1 : q11EdgeS003G009082F04LogP1 = N3.frac (81507500994497553276921) (3661589674536323822821369) := rfl
  have hBridge2 : q11EdgeS003G009082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt4 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge8 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge10 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (81507500994497553276921 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1 * 3661589674536323822821369 := rfl
  have hBridge15 : (q11EdgeS003G009082F04LogP0 * (q11EdgeS003G009082F04LogY ^ 2)) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81507500994497553276921 : Int) * 3661589674536323822821369 = (81507500994497553276921 : Int) * 3661589674536323822821369 := rfl
  have hBridge19 : (q11EdgeS003G009082F04LogP0 * (q11EdgeS003G009082F04LogY ^ 2)) = q11EdgeS003G009082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 0 q11EdgeS003G009082F04LogP0 q11EdgeS003G009082F04LogP1 q11EdgeS003G009082F04LogP0_exact hBridge19
theorem q11EdgeS003G009082F04LogP2_exact : (q11EdgeS003G009082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F04LogP2 := by
  have hBridge1 : q11EdgeS003G009082F04LogP2 = N3.frac (6643472718368019636462660288782322825311240241) (13407238944671021819413503796813139207379283034161) := rfl
  have hBridge2 : q11EdgeS003G009082F04LogP1 = N3.frac (81507500994497553276921) (3661589674536323822821369) := rfl
  have hBridge3 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt4 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge8 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge10 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge9.trans hBridge8
  have hInt11 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13407238944671021819413503796813139207379283034161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81507500994497553276921 : Int) * (81507500994497553276921 : Int) * (13407238944671021819413503796813139207379283034161 : Int) = (6643472718368019636462660288782322825311240241 : Int) * 3661589674536323822821369 * 3661589674536323822821369 := rfl
  have hBridge15 : (q11EdgeS003G009082F04LogP1 * (q11EdgeS003G009082F04LogY ^ 2)) = N3.frac (6643472718368019636462660288782322825311240241) (13407238944671021819413503796813139207379283034161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13407238944671021819413503796813139207379283034161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13407238944671021819413503796813139207379283034161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6643472718368019636462660288782322825311240241 : Int) * 13407238944671021819413503796813139207379283034161 = (6643472718368019636462660288782322825311240241 : Int) * 13407238944671021819413503796813139207379283034161 := rfl
  have hBridge19 : (q11EdgeS003G009082F04LogP1 * (q11EdgeS003G009082F04LogY ^ 2)) = q11EdgeS003G009082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 1 q11EdgeS003G009082F04LogP1 q11EdgeS003G009082F04LogP2 q11EdgeS003G009082F04LogP1_exact hBridge19
theorem q11EdgeS003G009082F04LogP3_exact : (q11EdgeS003G009082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F04LogP3 := by
  have hBridge1 : q11EdgeS003G009082F04LogP3 = N3.frac (541492859199298724197951074049180776497225663201272002177644231777961) (49091807683848692465278677638149521304772711799011625871640898409827786409) := rfl
  have hBridge2 : q11EdgeS003G009082F04LogP2 = N3.frac (6643472718368019636462660288782322825311240241) (13407238944671021819413503796813139207379283034161) := rfl
  have hBridge3 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt4 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge8 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge10 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge9.trans hBridge8
  have hInt11 : (13407238944671021819413503796813139207379283034161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49091807683848692465278677638149521304772711799011625871640898409827786409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6643472718368019636462660288782322825311240241 : Int) * (81507500994497553276921 : Int) * (49091807683848692465278677638149521304772711799011625871640898409827786409 : Int) = (541492859199298724197951074049180776497225663201272002177644231777961 : Int) * 13407238944671021819413503796813139207379283034161 * 3661589674536323822821369 := rfl
  have hBridge15 : (q11EdgeS003G009082F04LogP2 * (q11EdgeS003G009082F04LogY ^ 2)) = N3.frac (541492859199298724197951074049180776497225663201272002177644231777961) (49091807683848692465278677638149521304772711799011625871640898409827786409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49091807683848692465278677638149521304772711799011625871640898409827786409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49091807683848692465278677638149521304772711799011625871640898409827786409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (541492859199298724197951074049180776497225663201272002177644231777961 : Int) * 49091807683848692465278677638149521304772711799011625871640898409827786409 = (541492859199298724197951074049180776497225663201272002177644231777961 : Int) * 49091807683848692465278677638149521304772711799011625871640898409827786409 := rfl
  have hBridge19 : (q11EdgeS003G009082F04LogP2 * (q11EdgeS003G009082F04LogY ^ 2)) = q11EdgeS003G009082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 2 q11EdgeS003G009082F04LogP2 q11EdgeS003G009082F04LogP3 q11EdgeS003G009082F04LogP2_exact hBridge19
theorem q11EdgeS003G009082F04LogP4_exact : (q11EdgeS003G009082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F04LogP4 := by
  have hBridge1 : q11EdgeS003G009082F04LogP4 = N3.frac (44135729759700164353191361761276834899600514001281700868349717754079460130282472137617738081) (179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921) := rfl
  have hBridge2 : q11EdgeS003G009082F04LogP3 = N3.frac (541492859199298724197951074049180776497225663201272002177644231777961) (49091807683848692465278677638149521304772711799011625871640898409827786409) := rfl
  have hBridge3 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt4 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge8 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge10 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge9.trans hBridge8
  have hInt11 : (49091807683848692465278677638149521304772711799011625871640898409827786409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541492859199298724197951074049180776497225663201272002177644231777961 : Int) * (81507500994497553276921 : Int) * (179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921 : Int) = (44135729759700164353191361761276834899600514001281700868349717754079460130282472137617738081 : Int) * 49091807683848692465278677638149521304772711799011625871640898409827786409 * 3661589674536323822821369 := rfl
  have hBridge15 : (q11EdgeS003G009082F04LogP3 * (q11EdgeS003G009082F04LogY ^ 2)) = N3.frac (44135729759700164353191361761276834899600514001281700868349717754079460130282472137617738081) (179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44135729759700164353191361761276834899600514001281700868349717754079460130282472137617738081 : Int) * 179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921 = (44135729759700164353191361761276834899600514001281700868349717754079460130282472137617738081 : Int) * 179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921 := rfl
  have hBridge19 : (q11EdgeS003G009082F04LogP3 * (q11EdgeS003G009082F04LogY ^ 2)) = q11EdgeS003G009082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 3 q11EdgeS003G009082F04LogP3 q11EdgeS003G009082F04LogP4 q11EdgeS003G009082F04LogP3_exact hBridge19
theorem q11EdgeS003G009082F04LogP5_exact : (q11EdgeS003G009082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F04LogP5 := by
  have hBridge1 : q11EdgeS003G009082F04LogP5 = N3.frac (3597393037281636404130946802489837845756876448491722482576178934841330937405949655061295705026579737770657440128601) (658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849) := rfl
  have hBridge2 : q11EdgeS003G009082F04LogP4 = N3.frac (44135729759700164353191361761276834899600514001281700868349717754079460130282472137617738081) (179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921) := rfl
  have hBridge3 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt4 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge8 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge10 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge9.trans hBridge8
  have hInt11 : (179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44135729759700164353191361761276834899600514001281700868349717754079460130282472137617738081 : Int) * (81507500994497553276921 : Int) * (658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849 : Int) = (3597393037281636404130946802489837845756876448491722482576178934841330937405949655061295705026579737770657440128601 : Int) * 179754056119503334875479196970378975045110534886854294495481831581063351010708314520656374292973921 * 3661589674536323822821369 := rfl
  have hBridge15 : (q11EdgeS003G009082F04LogP4 * (q11EdgeS003G009082F04LogY ^ 2)) = N3.frac (3597393037281636404130946802489837845756876448491722482576178934841330937405949655061295705026579737770657440128601) (658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3597393037281636404130946802489837845756876448491722482576178934841330937405949655061295705026579737770657440128601 : Int) * 658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849 = (3597393037281636404130946802489837845756876448491722482576178934841330937405949655061295705026579737770657440128601 : Int) * 658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849 := rfl
  have hBridge19 : (q11EdgeS003G009082F04LogP4 * (q11EdgeS003G009082F04LogY ^ 2)) = q11EdgeS003G009082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 4 q11EdgeS003G009082F04LogP4 q11EdgeS003G009082F04LogP5 q11EdgeS003G009082F04LogP4_exact hBridge19
theorem q11EdgeS003G009082F04LogP6_exact : (q11EdgeS003G009082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F04LogP6 := by
  have hBridge1 : q11EdgeS003G009082F04LogP6 = N3.frac (293214516563831552961721999524954179530692571589732517281766437201451149767943548838517863794499576063914278405247932979825928791205317521) (2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281) := rfl
  have hBridge2 : q11EdgeS003G009082F04LogP5 = N3.frac (3597393037281636404130946802489837845756876448491722482576178934841330937405949655061295705026579737770657440128601) (658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849) := rfl
  have hBridge3 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hInt4 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge8 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge10 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge9.trans hBridge8
  have hInt11 : (658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3597393037281636404130946802489837845756876448491722482576178934841330937405949655061295705026579737770657440128601 : Int) * (81507500994497553276921 : Int) * (2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281 : Int) = (293214516563831552961721999524954179530692571589732517281766437201451149767943548838517863794499576063914278405247932979825928791205317521 : Int) * 658185595843196303534277630051534970555862363951321955904020741882239662661222643636876709540643362083879080553691758517849 * 3661589674536323822821369 := rfl
  have hBridge15 : (q11EdgeS003G009082F04LogP5 * (q11EdgeS003G009082F04LogY ^ 2)) = N3.frac (293214516563831552961721999524954179530692571589732517281766437201451149767943548838517863794499576063914278405247932979825928791205317521) (2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (293214516563831552961721999524954179530692571589732517281766437201451149767943548838517863794499576063914278405247932979825928791205317521 : Int) * 2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281 = (293214516563831552961721999524954179530692571589732517281766437201451149767943548838517863794499576063914278405247932979825928791205317521 : Int) * 2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281 := rfl
  have hBridge19 : (q11EdgeS003G009082F04LogP5 * (q11EdgeS003G009082F04LogY ^ 2)) = q11EdgeS003G009082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04LogY ^ 2) 5 q11EdgeS003G009082F04LogP5 q11EdgeS003G009082F04LogP6 q11EdgeS003G009082F04LogP5_exact hBridge19
def q11EdgeS003G009082F04LogPositive : QI := ⟨((530272778857 : Rat) / 137438953472), ((1060545557735 : Rat) / 274877906944)⟩
theorem q11EdgeS003G009082F04LogPositive_exact : logPos q11EdgeS003G009082F04LogArgument q11EdgeS003G009082F04LogK = q11EdgeS003G009082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082F04LogArgument q11EdgeS003G009082F04LogK q11EdgeS003G009082F04LogDown q11EdgeS003G009082F04LogUp q11EdgeS003G009082F04LogY q11EdgeS003G009082F04LogH0 q11EdgeS003G009082F04LogP6 q11EdgeS003G009082F04LogPositive
    q11EdgeS003G009082F04LogDown_exact q11EdgeS003G009082F04LogUp_exact q11EdgeS003G009082F04LogY_exact q11EdgeS003G009082F04LogH0_exact q11EdgeS003G009082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F04LogDown = N3.frac (814016442187) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082F04LogUp = N3.frac (203504110547) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G009082F04LogY = N3.frac (-285495185589) (1913528069963) := rfl
  have hBridge7 : q11EdgeS003G009082F04LogH0 = N3.frac (255307224189285100189510711506595174470686019513731183055761654994620390587778693674569188656343031928755790409727203183285548) (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865) := rfl
  have hBridge8 : q11EdgeS003G009082F04LogP6 = N3.frac (293214516563831552961721999524954179530692571589732517281766437201451149767943548838517863794499576063914278405247932979825928791205317521) (2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (814016442187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 814016442186 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1913528069963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1913528069962 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-285495185589 : Int) * 1 < (0 : Int) * 1913528069963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285495185588 rfl
  have hBridge16 : q11EdgeS003G009082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082F04LogY) = N3.frac (285495185589) (1913528069963) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-285495185589) (1913528069963))
  have hInt18 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-285495185589 : Int) * (255307224189285100189510711506595174470686019513731183055761654994620390587778693674569188656343031928755790409727203183285548 : Int) * (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 : Int) = (-72888983352132379743836819652678827133000339981220359640361205828438937207461546945881110885063807442547087008883454223674019109041567772 : Int) * 1913528069963 * 253401454399630576860696887569840963664007010121258953023047985624662270124570717800197533173147694402293446013171327029371865 := rfl
  have hBridge22 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0) = N3.frac (-72888983352132379743836819652678827133000339981220359640361205828438937207461546945881110885063807442547087008883454223674019109041567772) (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-72888983352132379743836819652678827133000339981220359640361205828438937207461546945881110885063807442547087008883454223674019109041567772 : Int) * (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 : Int) = (-145777966704264759487673639305357654266000679962440719280722411656877874414923093891762221770127614885094174017766908447348038218083135544 : Int) * 1 * 484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) = N3.frac (-145777966704264759487673639305357654266000679962440719280722411656877874414923093891762221770127614885094174017766908447348038218083135544) (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4611613329289197512216152049312497997588398838405962222249646165528780605327565179357341366522740665689835997943525294133015683952325349572273989212845208404603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285495185589 : Int) * (293214516563831552961721999524954179530692571589732517281766437201451149767943548838517863794499576063914278405247932979825928791205317521 : Int) * (4611613329289197512216152049312497997588398838405962222249646165528780605327565179357341366522740665689835997943525294133015683952325349572273989212845208404603 : Int) = (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869 : Int) * 1913528069963 * 2410005581667985523064664274125798727233227047102367107158471810917121305846064054693300494173776496507974261550456556307732959744725076900925115281 := rfl
  have hBridge32 : ((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) = N3.frac (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869) (4611613329289197512216152049312497997588398838405962222249646165528780605327565179357341366522740665689835997943525294133015683952325349572273989212845208404603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1913528069963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-285495185589 : Int) * (-285495185589 : Int) * (3661589674536323822821369 : Int) = (81507500994497553276921 : Int) * 1913528069963 * 1913528069963 := rfl
  have hBridge37 : (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) = N3.frac (81507500994497553276921) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082F04LogY ^ 2) = (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogY) := pow_two q11EdgeS003G009082F04LogY
  have hBridge39 : (q11EdgeS003G009082F04LogY ^ 2) = N3.frac (81507500994497553276921) (3661589674536323822821369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3661589674536323822821369 - (81507500994497553276921 : Int) * 1) * (3661589674536323822821369 : Int) = (3580082173541826269544448 : Int) * 1 * 3661589674536323822821369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2)) = N3.frac (3580082173541826269544448) (3661589674536323822821369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4611613329289197512216152049312497997588398838405962222249646165528780605327565179357341366522740665689835997943525294133015683952325349572273989212845208404603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3661589674536323822821369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4508958168161435103517619213442748694614044810972805020650498339453295161699331377607459387052453547263211984950447677282382190081745367982777930378571967102976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3580082173541826269544448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869 : Int) * 3661589674536323822821369 * (4508958168161435103517619213442748694614044810972805020650498339453295161699331377607459387052453547263211984950447677282382190081745367982777930378571967102976 : Int) = (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869 : Int) * 4611613329289197512216152049312497997588398838405962222249646165528780605327565179357341366522740665689835997943525294133015683952325349572273989212845208404603 * (3580082173541826269544448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))) = N3.frac (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869) (4508958168161435103517619213442748694614044810972805020650498339453295161699331377607459387052453547263211984950447677282382190081745367982777930378571967102976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4508958168161435103517619213442748694614044810972805020650498339453295161699331377607459387052453547263211984950447677282382190081745367982777930378571967102976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869 : Int) * (2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488 : Int) = (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869 : Int) * 1 * 4508958168161435103517619213442748694614044810972805020650498339453295161699331377607459387052453547263211984950447677282382190081745367982777930378571967102976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2)))) = N3.frac (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869) (2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G009082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G009082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G009082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((203504110547 : Int) * 1099511627776 - (814016442187 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G009082F04LogUp - q11EdgeS003G009082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814016442187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (814016442187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (814016442187 : Int) = (1 : Int) * 1099511627776 * (814016442187 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082F04LogUp - q11EdgeS003G009082F04LogDown) / q11EdgeS003G009082F04LogDown) = N3.frac (1) (814016442187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-145777966704264759487673639305357654266000679962440719280722411656877874414923093891762221770127614885094174017766908447348038218083135544 : Int) * 2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488 - (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869 : Int) * 484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995) * (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) = (-260948549978784943334705067832797818711361901595644363145139797108515524483252137802777496221469578555133492473177863126209388988588328401032490058007569994204421 : Int) * 484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 * 2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) = N3.frac (-260948549978784943334705067832797818711361901595644363145139797108515524483252137802777496221469578555133492473177863126209388988588328401032490058007569994204421) (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-260948549978784943334705067832797818711361901595644363145139797108515524483252137802777496221469578555133492473177863126209388988588328401032490058007569994204421 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880) * (82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 : Int) = (319371766660808935934471143557951731302295784780419640040967492480669294992389353942125580887568377825194929137825396395444116753794701138020277322549091198331681635397984394251 : Int) * 867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) + ((q11EdgeS003G009082F04LogK : Rat) * L2.lo)) = N3.frac (319371766660808935934471143557951731302295784780419640040967492480669294992389353942125580887568377825194929137825396395444116753794701138020277322549091198331681635397984394251) (82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-145777966704264759487673639305357654266000679962440719280722411656877874414923093891762221770127614885094174017766908447348038218083135544 : Int) * 2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488 + (83711332823780003777740904867400963321836300647714353788226058794579609783116477758527942915702480225749029039093273577634037333159460556661568404869 : Int) * 484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995) * (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) = (-260948549914327217060394464923937321963463159837830411646399744691581459211425838269777808347403062510042582699351110766107568333810119654499705429378162322455291 : Int) * 484890795963142252640449642782678984566843346888234850973927096187894962685175961216117514712966974767163916630348066487365439045663790995 * 2254479084080717551758809606721374347307022405486402510325249169726647580849665688803729693526226773631605992475223838641191095040872683991388965189285983551488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) = N3.frac (-260948549914327217060394464923937321963463159837830411646399744691581459211425838269777808347403062510042582699351110766107568333810119654499705429378162322455291) (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814016442187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-260948549914327217060394464923937321963463159837830411646399744691581459211425838269777808347403062510042582699351110766107568333810119654499705429378162322455291 : Int) * 814016442187 + (1 : Int) * 867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880) * (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) = (-260948549913260930923668395268136233521870077636752098225169586840906028490496427640240031145519624883784666803669561332969077214880164757653980023715491321101051 : Int) * 867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 * 814016442187 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) + ((q11EdgeS003G009082F04LogUp - q11EdgeS003G009082F04LogDown) / q11EdgeS003G009082F04LogDown)) = N3.frac (-260948549913260930923668395268136233521870077636752098225169586840906028490496427640240031145519624883784666803669561332969077214880164757653980023715491321101051) (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-260948549913260930923668395268136233521870077636752098225169586840906028490496427640240031145519624883784666803669561332969077214880164757653980023715491321101051 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880) * (82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 : Int) = (319371766667057792709396806480704878688279697644190948907682869527662844891643870137862086490186851012878553525714675345213072138652444469036785564568410215086163762548257776629 : Int) * 867974447371076257427141698587729123713203626112264966475220930344759318627121290189435932007597307848168307102961177876858571590735983336684751597875103667322880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) + ((q11EdgeS003G009082F04LogUp - q11EdgeS003G009082F04LogDown) / q11EdgeS003G009082F04LogDown)) + ((q11EdgeS003G009082F04LogK : Rat) * L2.hi)) = N3.frac (319371766667057792709396806480704878688279697644190948907682869527662844891643870137862086490186851012878553525714675345213072138652444469036785564568410215086163762548257776629) (82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4242182230856 : Int) * 82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 ≤ (319371766660808935934471143557951731302295784780419640040967492480669294992389353942125580887568377825194929137825396395444116753794701138020277322549091198331681635397984394251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60160516646295338815480207233054008782183666451137430431448256723891848197697867693050979751596713314440397771745648874045496840557495092919795621312229559843562912362346315776 rfl
  have hInt115 : (319371766660808935934471143557951731302295784780419640040967492480669294992389353942125580887568377825194929137825396395444116753794701138020277322549091198331681635397984394251 : Int) * 1099511627776 < ((4242182230856 : Int)+1) * 82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22615977129175037907536693648496696527989714029844869990764432708706200835192575173220604950665908359922577072515632890639044059743101462473876520513933128156437087637653684223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) + ((q11EdgeS003G009082F04LogK : Rat) * L2.lo))) = N3.frac (4242182230856) 1099511627776 := root129_rdn_cert (4242182230856 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4242182230940 : Int)-1) * 82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 < (319371766667057792709396806480704878688279697644190948907682869527662844891643870137862086490186851012878553525714675345213072138652444469036785564568410215086163762548257776629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60402217619855372397280263854756868232730636777892538817261130520267689761391416113690711941632519969826204617455136721286514199577346905626621200493186622739653734202400047103 rfl
  have hInt119 : (319371766667057792709396806480704878688279697644190948907682869527662844891643870137862086490186851012878553525714675345213072138652444469036785564568410215086163762548257776629 : Int) * 1099511627776 ≤ (4242182230940 : Int) * 82776493775470376723016900881550705310173380480982300422212689432598049032890442866271584702262621674362974844261281764684540900300596555393672141826162688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22374276155615004325736637026793837077442743703089761604951558912330359271499026752580872760630101704536770226806145043398026700723249649767050941332976065260346265797599952896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) + ((q11EdgeS003G009082F04LogUp - q11EdgeS003G009082F04LogDown) / q11EdgeS003G009082F04LogDown)) + ((q11EdgeS003G009082F04LogK : Rat) * L2.hi))) = N3.frac (4242182230940) 1099511627776 := root129_rup_cert (4242182230940 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082F04LogPositive.lo = N3.frac (530272778857) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G009082F04LogPositive.hi = N3.frac (1060545557735) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4242182230856 : Int) * 137438953472 = (530272778857 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) + ((q11EdgeS003G009082F04LogK : Rat) * L2.lo))) = q11EdgeS003G009082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4242182230940 : Int) * 274877906944 = (1060545557735 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082F04LogY * q11EdgeS003G009082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082F04LogY) * q11EdgeS003G009082F04LogP6) / ((1 : Rat) - (q11EdgeS003G009082F04LogY ^ 2))))) + ((q11EdgeS003G009082F04LogUp - q11EdgeS003G009082F04LogDown) / q11EdgeS003G009082F04LogDown)) + ((q11EdgeS003G009082F04LogK : Rat) * L2.hi))) = q11EdgeS003G009082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082F04LogValue : QI := ⟨((530272778857 : Rat) / 137438953472), ((1060545557735 : Rat) / 274877906944)⟩
theorem q11EdgeS003G009082F04LogValue_exact : logI q11EdgeS003G009082F04LogArgument = q11EdgeS003G009082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082F04LogArgument q11EdgeS003G009082F04LogK q11EdgeS003G009082F04LogPositive q11EdgeS003G009082F04LogValue q11EdgeS003G009082F04LogK_exact q11EdgeS003G009082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F04LogArgument = N3.frac (1209886086788352032055602897595886928611803641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (1209886086788352032055602897595886928611803641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1209886086788352032055602897595886928611803640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F04LogPositive.lo = N3.frac (530272778857) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G009082F04LogPositive.hi = N3.frac (1060545557735) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G009082F04LogValue.lo = N3.frac (530272778857) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G009082F04LogValue.hi = N3.frac (1060545557735) (274877906944) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (530272778857 : Int) * 137438953472 = (530272778857 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G009082F04LogPositive.lo = q11EdgeS003G009082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1060545557735 : Int) * 274877906944 = (1060545557735 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G009082F04LogPositive.hi = q11EdgeS003G009082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082F04AtanMagnitude : Rat := ((34763363378211483229621 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082F04AtanReduced : Rat := ((1180954454150000000000 : Rat) / 34763363378211483229621)
def q11EdgeS003G009082F04AtanRatio : Rat := ((1180954454150000000000 : Rat) / 34763363378211483229621)
def q11EdgeS003G009082F04AtanDown : Rat := ((37351770025 : Rat) / 1099511627776)
def q11EdgeS003G009082F04AtanUp : Rat := ((18675885013 : Rat) / 549755813888)
def q11EdgeS003G009082F04AtanIndex : Nat := 0
theorem q11EdgeS003G009082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082F04AtanArgument = q11EdgeS003G009082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082F04AtanArgument = N3.frac (34763363378211483229621) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (34763363378211483229621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34763363378211483229621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082F04AtanMagnitude = N3.frac (34763363378211483229621) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34763363378211483229621 : Int) * 1180954454150000000000 = (34763363378211483229621 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082F04AtanArgument = q11EdgeS003G009082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082F04AtanMagnitude = q11EdgeS003G009082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G009082F04AtanMagnitude = N3.frac (34763363378211483229621) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (34763363378211483229621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33582408924061483229620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (34763363378211483229621 : Int) = (1180954454150000000000 : Int) * 1 * (34763363378211483229621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082F04AtanMagnitude) = N3.frac (1180954454150000000000) (34763363378211483229621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082F04AtanReduced = N3.frac (1180954454150000000000) (34763363378211483229621) := rfl
  have hInt14 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 34763363378211483229621 = (1180954454150000000000 : Int) * 34763363378211483229621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082F04AtanMagnitude) = q11EdgeS003G009082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082F04AtanIndex_exact : atIdx q11EdgeS003G009082F04AtanReduced = q11EdgeS003G009082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G009082F04AtanReduced = N3.frac (1180954454150000000000) (34763363378211483229621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34763363378211483229621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34763363378211483229620 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1180954454150000000000 : Int) * 8 < (1 : Int) * 34763363378211483229621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25315727745011483229620 rfl
  have hBridge13 : q11EdgeS003G009082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082F04AtanIndex]
theorem q11EdgeS003G009082F04AtanRatio_exact : (q11EdgeS003G009082F04AtanReduced - (q11EdgeS003G009082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082F04AtanReduced * ((q11EdgeS003G009082F04AtanIndex : Rat) / 4)) = q11EdgeS003G009082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G009082F04AtanReduced = N3.frac (1180954454150000000000) (34763363378211483229621) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 1 - (0 : Int) * 34763363378211483229621) * (34763363378211483229621 : Int) = (1180954454150000000000 : Int) * 34763363378211483229621 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082F04AtanReduced - ((q11EdgeS003G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1180954454150000000000) (34763363378211483229621) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34763363378211483229621 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082F04AtanReduced * ((q11EdgeS003G009082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082F04AtanReduced * ((q11EdgeS003G009082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1180954454150000000000 : Int) * 1 * (34763363378211483229621 : Int) = (1180954454150000000000 : Int) * 34763363378211483229621 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F04AtanReduced - ((q11EdgeS003G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F04AtanReduced * ((q11EdgeS003G009082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1180954454150000000000) (34763363378211483229621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082F04AtanRatio = N3.frac (1180954454150000000000) (34763363378211483229621) := rfl
  have hInt35 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34763363378211483229621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1180954454150000000000 : Int) * 34763363378211483229621 = (1180954454150000000000 : Int) * 34763363378211483229621 := rfl
  have hBridge38 : ((q11EdgeS003G009082F04AtanReduced - ((q11EdgeS003G009082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082F04AtanReduced * ((q11EdgeS003G009082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082F04AtanDown_exact : rdn q11EdgeS003G009082F04AtanRatio = q11EdgeS003G009082F04AtanDown := by
  have hBridge1 : q11EdgeS003G009082F04AtanRatio = N3.frac (1180954454150000000000) (34763363378211483229621) := rfl
  have hInt2 : 0 < (34763363378211483229621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37351770025 : Int) * 34763363378211483229621 ≤ (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13321641063452140089475 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 < ((37351770025 : Int)+1) * 34763363378211483229621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21441722314759343140145 rfl
  have hBridge5 : (rdn q11EdgeS003G009082F04AtanRatio) = N3.frac (37351770025) 1099511627776 := root129_rdn_cert (37351770025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37351770025 : Int) * 1099511627776 = (37351770025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082F04AtanRatio) = q11EdgeS003G009082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082F04AtanUp_exact : rup q11EdgeS003G009082F04AtanRatio = q11EdgeS003G009082F04AtanUp := by
  have hBridge1 : q11EdgeS003G009082F04AtanRatio = N3.frac (1180954454150000000000) (34763363378211483229621) := rfl
  have hInt2 : 0 < (34763363378211483229621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37351770026 : Int)-1) * 34763363378211483229621 < (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13321641063452140089474 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 ≤ (37351770026 : Int) * 34763363378211483229621 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21441722314759343140146 rfl
  have hBridge5 : (rup q11EdgeS003G009082F04AtanRatio) = N3.frac (37351770026) 1099511627776 := root129_rup_cert (37351770026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082F04AtanUp = N3.frac (18675885013) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37351770026 : Int) * 549755813888 = (18675885013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082F04AtanRatio) = q11EdgeS003G009082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082F04AtanH0 : Rat := ((1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G009082F04AtanH1 : Rat := ((493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G009082F04AtanH2 : Rat := ((1223416605635722642591784032746728221804737807849408005412292890669965507893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G009082F04AtanH3 : Rat := ((144558913552780218209408578482352614153666834643999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G009082F04AtanH4 : Rat := ((13285627623244916525262311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G009082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082F04AtanP1 : Rat := ((1395154724000488500625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G009082F04AtanP2 : Rat := ((1946456703900879243909291643632860625390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G009082F04AtanP3 : Rat := ((2715608265509731750209987483556809239558546743748541211181640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G009082F04AtanP4 : Rat := ((3788693700160675095613208699568714655703913842652124863697160417263562988433837890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G009082F04AtanP5 : Rat := ((5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G009082F04AtanP6 : Rat := ((7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G009082F04AtanH6_exact : hsum (-q11EdgeS003G009082F04AtanDown ^ 2) 6 0 = q11EdgeS003G009082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge8 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (-1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082F04AtanH5_exact : hsum (-q11EdgeS003G009082F04AtanDown ^ 2) 5 1 = q11EdgeS003G009082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge8 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (-1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1395154724000488500625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH6)) = q11EdgeS003G009082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F04AtanDown ^ 2) 5 0 q11EdgeS003G009082F04AtanH6 q11EdgeS003G009082F04AtanH5 q11EdgeS003G009082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6efbccee73dda275 : q11EdgeS003G009082F04AtanH4 = N3.frac (13285627623244916525262311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanH4_exact : hsum (-q11EdgeS003G009082F04AtanDown ^ 2) 4 2 = q11EdgeS003G009082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge8 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (-1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F04AtanH4 = N3.frac (13285627623244916525262311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6efbccee73dda275
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1395154724000488500625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1395154724000488500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH5) = N3.frac (-1395154724000488500625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1395154724000488500625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285627623244916525262311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH5)) = N3.frac (13285627623244916525262311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285627623244916525262311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285627623244916525262311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH5)) = q11EdgeS003G009082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F04AtanDown ^ 2) 4 1 q11EdgeS003G009082F04AtanH5 q11EdgeS003G009082F04AtanH4 q11EdgeS003G009082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ae5814b97d57f7ea : q11EdgeS003G009082F04AtanH3 = N3.frac (144558913552780218209408578482352614153666834643999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanH3_exact : hsum (-q11EdgeS003G009082F04AtanDown ^ 2) 3 3 = q11EdgeS003G009082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge8 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (-1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F04AtanH3 = N3.frac (144558913552780218209408578482352614153666834643999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae5814b97d57f7ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F04AtanH4 = N3.frac (13285627623244916525262311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6efbccee73dda275
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1395154724000488500625 : Int) * (13285627623244916525262311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-18535506139881527536602850937057827467212444375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH4) = N3.frac (-18535506139881527536602850937057827467212444375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-18535506139881527536602850937057827467212444375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144558913552780218209408578482352614153666834643999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH4)) = N3.frac (144558913552780218209408578482352614153666834643999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144558913552780218209408578482352614153666834643999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144558913552780218209408578482352614153666834643999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH4)) = q11EdgeS003G009082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F04AtanDown ^ 2) 3 2 q11EdgeS003G009082F04AtanH4 q11EdgeS003G009082F04AtanH3 q11EdgeS003G009082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a615756f9bae20a1 : q11EdgeS003G009082F04AtanH2 = N3.frac (1223416605635722642591784032746728221804737807849408005412292890669965507893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanH2_exact : hsum (-q11EdgeS003G009082F04AtanDown ^ 2) 2 4 = q11EdgeS003G009082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge8 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (-1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F04AtanH2 = N3.frac (1223416605635722642591784032746728221804737807849408005412292890669965507893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a615756f9bae20a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F04AtanH3 = N3.frac (144558913552780218209408578482352614153666834643999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ae5814b97d57f7ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1395154724000488500625 : Int) * (144558913552780218209408578482352614153666834643999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-201682051139539561888227053622861932741706537079186513196041365163999375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH3) = N3.frac (-201682051139539561888227053622861932741706537079186513196041365163999375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-201682051139539561888227053622861932741706537079186513196041365163999375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223416605635722642591784032746728221804737807849408005412292890669965507893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH3)) = N3.frac (1223416605635722642591784032746728221804737807849408005412292890669965507893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223416605635722642591784032746728221804737807849408005412292890669965507893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223416605635722642591784032746728221804737807849408005412292890669965507893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH3)) = q11EdgeS003G009082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F04AtanDown ^ 2) 2 3 q11EdgeS003G009082F04AtanH3 q11EdgeS003G009082F04AtanH2 q11EdgeS003G009082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ace9dd8aae9b882 : q11EdgeS003G009082F04AtanH1 = N3.frac (493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanH1_exact : hsum (-q11EdgeS003G009082F04AtanDown ^ 2) 1 5 = q11EdgeS003G009082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge8 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (-1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F04AtanH1 = N3.frac (493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ace9dd8aae9b882
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F04AtanH2 = N3.frac (1223416605635722642591784032746728221804737807849408005412292890669965507893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a615756f9bae20a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1395154724000488500625 : Int) * (1223416605635722642591784032746728221804737807849408005412292890669965507893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-341371091354664221548435905181520262462972311081112522480294711961268362342750714270266834586625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH2) = N3.frac (-341371091354664221548435905181520262462972311081112522480294711961268362342750714270266834586625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-341371091354664221548435905181520262462972311081112522480294711961268362342750714270266834586625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH2)) = N3.frac (493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH2)) = q11EdgeS003G009082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F04AtanDown ^ 2) 1 4 q11EdgeS003G009082F04AtanH2 q11EdgeS003G009082F04AtanH1 q11EdgeS003G009082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab0b544d20975d41 : q11EdgeS003G009082F04AtanH0 = N3.frac (1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanH0_exact : hsum (-q11EdgeS003G009082F04AtanDown ^ 2) 0 6 = q11EdgeS003G009082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge8 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (-1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082F04AtanH0 = N3.frac (1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab0b544d20975d41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082F04AtanH1 = N3.frac (493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ace9dd8aae9b882
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1395154724000488500625 : Int) * (493071634206375564811701578219985018210761772353305677335286316694971488292985216341033975247762431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-687911219733665725966693213174262853594244263406213606257865134173743874637528462146743849072713181349428810477395019375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH1) = N3.frac (-687911219733665725966693213174262853594244263406213606257865134173743874637528462146743849072713181349428810477395019375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-687911219733665725966693213174262853594244263406213606257865134173743874637528462146743849072713181349428810477395019375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH1)) = N3.frac (1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082F04AtanDown ^ 2)) * q11EdgeS003G009082F04AtanH1)) = q11EdgeS003G009082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082F04AtanDown ^ 2) 0 5 q11EdgeS003G009082F04AtanH1 q11EdgeS003G009082F04AtanH0 q11EdgeS003G009082F04AtanH1_exact hBridge33
theorem q11EdgeS003G009082F04AtanP0_exact : (q11EdgeS003G009082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_564353f516ec6ed7 : q11EdgeS003G009082F04AtanP1 = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanP1_exact : (q11EdgeS003G009082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G009082F04AtanP1 = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_564353f516ec6ed7
  have hBridge2 : q11EdgeS003G009082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge10 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1395154724000488500625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F04AtanP0 * (q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1395154724000488500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1395154724000488500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F04AtanP0 * (q11EdgeS003G009082F04AtanDown ^ 2)) = q11EdgeS003G009082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04AtanDown ^ 2) 0 q11EdgeS003G009082F04AtanP0 q11EdgeS003G009082F04AtanP1 q11EdgeS003G009082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1242757137c77076 : q11EdgeS003G009082F04AtanP2 = N3.frac (1946456703900879243909291643632860625390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanP2_exact : (q11EdgeS003G009082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G009082F04AtanP2 = N3.frac (1946456703900879243909291643632860625390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1242757137c77076
  have hBridge2 : q11EdgeS003G009082F04AtanP1 = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_564353f516ec6ed7
  have hBridge3 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge10 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1395154724000488500625 : Int) * (1395154724000488500625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1946456703900879243909291643632860625390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F04AtanP1 * (q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (1946456703900879243909291643632860625390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1946456703900879243909291643632860625390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1946456703900879243909291643632860625390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F04AtanP1 * (q11EdgeS003G009082F04AtanDown ^ 2)) = q11EdgeS003G009082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04AtanDown ^ 2) 1 q11EdgeS003G009082F04AtanP1 q11EdgeS003G009082F04AtanP2 q11EdgeS003G009082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bff2eb2ddaffd5eb : q11EdgeS003G009082F04AtanP3 = N3.frac (2715608265509731750209987483556809239558546743748541211181640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanP3_exact : (q11EdgeS003G009082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G009082F04AtanP3 = N3.frac (2715608265509731750209987483556809239558546743748541211181640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bff2eb2ddaffd5eb
  have hBridge2 : q11EdgeS003G009082F04AtanP2 = N3.frac (1946456703900879243909291643632860625390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1242757137c77076
  have hBridge3 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge10 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1946456703900879243909291643632860625390625 : Int) * (1395154724000488500625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2715608265509731750209987483556809239558546743748541211181640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F04AtanP2 * (q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (2715608265509731750209987483556809239558546743748541211181640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2715608265509731750209987483556809239558546743748541211181640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2715608265509731750209987483556809239558546743748541211181640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F04AtanP2 * (q11EdgeS003G009082F04AtanDown ^ 2)) = q11EdgeS003G009082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04AtanDown ^ 2) 2 q11EdgeS003G009082F04AtanP2 q11EdgeS003G009082F04AtanP3 q11EdgeS003G009082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f41a34ad260acf96 : q11EdgeS003G009082F04AtanP4 = N3.frac (3788693700160675095613208699568714655703913842652124863697160417263562988433837890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanP4_exact : (q11EdgeS003G009082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G009082F04AtanP4 = N3.frac (3788693700160675095613208699568714655703913842652124863697160417263562988433837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f41a34ad260acf96
  have hBridge2 : q11EdgeS003G009082F04AtanP3 = N3.frac (2715608265509731750209987483556809239558546743748541211181640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bff2eb2ddaffd5eb
  have hBridge3 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge10 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2715608265509731750209987483556809239558546743748541211181640625 : Int) * (1395154724000488500625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3788693700160675095613208699568714655703913842652124863697160417263562988433837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F04AtanP3 * (q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (3788693700160675095613208699568714655703913842652124863697160417263562988433837890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3788693700160675095613208699568714655703913842652124863697160417263562988433837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3788693700160675095613208699568714655703913842652124863697160417263562988433837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F04AtanP3 * (q11EdgeS003G009082F04AtanDown ^ 2)) = q11EdgeS003G009082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04AtanDown ^ 2) 3 q11EdgeS003G009082F04AtanP3 q11EdgeS003G009082F04AtanP4 q11EdgeS003G009082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_572335e95e16ecfa : q11EdgeS003G009082F04AtanP5 = N3.frac (5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanP5_exact : (q11EdgeS003G009082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G009082F04AtanP5 = N3.frac (5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_572335e95e16ecfa
  have hBridge2 : q11EdgeS003G009082F04AtanP4 = N3.frac (3788693700160675095613208699568714655703913842652124863697160417263562988433837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f41a34ad260acf96
  have hBridge3 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge10 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3788693700160675095613208699568714655703913842652124863697160417263562988433837890625 : Int) * (1395154724000488500625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F04AtanP4 * (q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F04AtanP4 * (q11EdgeS003G009082F04AtanDown ^ 2)) = q11EdgeS003G009082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04AtanDown ^ 2) 4 q11EdgeS003G009082F04AtanP4 q11EdgeS003G009082F04AtanP5 q11EdgeS003G009082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c11975b3775e4b0 : q11EdgeS003G009082F04AtanP6 = N3.frac (7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanP6_exact : (q11EdgeS003G009082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G009082F04AtanP6 = N3.frac (7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c11975b3775e4b0
  have hBridge2 : q11EdgeS003G009082F04AtanP5 = N3.frac (5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_572335e95e16ecfa
  have hBridge3 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37351770025 : Int) * (37351770025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1395154724000488500625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082F04AtanDown ^ 2) = (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanDown) := pow_two q11EdgeS003G009082F04AtanDown
  have hBridge10 : (q11EdgeS003G009082F04AtanDown ^ 2) = N3.frac (1395154724000488500625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5285813913570056197914381846385818001721343697204862713952031176184565159059584805865240860080718994140625 : Int) * (1395154724000488500625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082F04AtanP5 * (q11EdgeS003G009082F04AtanDown ^ 2)) = N3.frac (7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082F04AtanP5 * (q11EdgeS003G009082F04AtanDown ^ 2)) = q11EdgeS003G009082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082F04AtanDown ^ 2) 5 q11EdgeS003G009082F04AtanP5 q11EdgeS003G009082F04AtanP6 q11EdgeS003G009082F04AtanP5_exact hBridge19
def q11EdgeS003G009082F04AtanSeries : QI := ⟨((1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Rat) / (9009 * 2 ^ 520)), ((1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G009082F04AtanShifted : QI := ⟨((1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Rat) / (9009 * 2 ^ 520)), ((1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G009082F04AtanPositive : QI := ⟨((4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G009082F04AtanValue : QI := ⟨((52805356711 : Rat) / 34359738368), ((844885707377 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_947994ce55b8478e : q11EdgeS003G009082F04AtanSeries.lo = N3.frac (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09c8cc31e6b43577 : q11EdgeS003G009082F04AtanSeries.hi = N3.frac (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanSeries_exact : atser q11EdgeS003G009082F04AtanRatio = q11EdgeS003G009082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082F04AtanRatio q11EdgeS003G009082F04AtanDown q11EdgeS003G009082F04AtanUp q11EdgeS003G009082F04AtanH0 q11EdgeS003G009082F04AtanP6 q11EdgeS003G009082F04AtanSeries
    q11EdgeS003G009082F04AtanDown_exact q11EdgeS003G009082F04AtanUp_exact q11EdgeS003G009082F04AtanH0_exact q11EdgeS003G009082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F04AtanDown = N3.frac (37351770025) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082F04AtanUp = N3.frac (18675885013) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082F04AtanH0 = N3.frac (1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab0b544d20975d41
  have hBridge7 : q11EdgeS003G009082F04AtanP6 = N3.frac (7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7c11975b3775e4b0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (37351770025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37351770025 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (37351770025 : Int) * (1788811254294493986905585292984912966056891870167245680785389068948495058183033419416197485974062804003731469366636617890193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (66815266588539733022642783251594714902797656200779118956370413883513055983101658638923178256086356970054027085637943359178289638864825 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanH0) = N3.frac (66815266588539733022642783251594714902797656200779118956370413883513055983101658638923178256086356970054027085637943359178289638864825) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37351770025 : Int) * (7374528251704773732866141448958982610934220916867966938613561391037977140997376784577067524929343799817746257841587066650390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (275451683300542022664676899510636194141589070089396944380397037424269618211741016785796593080056803984952095136703312994539737701416015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanP6) = N3.frac (275451683300542022664676899510636194141589070089396944380397037424269618211741016785796593080056803984952095136703312994539737701416015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (275451683300542022664676899510636194141589070089396944380397037424269618211741016785796593080056803984952095136703312994539737701416015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (275451683300542022664676899510636194141589070089396944380397037424269618211741016785796593080056803984952095136703312994539737701416015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanP6) / (13 : Rat)) = N3.frac (275451683300542022664676899510636194141589070089396944380397037424269618211741016785796593080056803984952095136703312994539737701416015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((66815266588539733022642783251594714902797656200779118956370413883513055983101658638923178256086356970054027085637943359178289638864825 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (275451683300542022664676899510636194141589070089396944380397037424269618211741016785796593080056803984952095136703312994539737701416015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanH0) - ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanP6) / (13 : Rat))) = N3.frac (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((66815266588539733022642783251594714902797656200779118956370413883513055983101658638923178256086356970054027085637943359178289638864825 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (275451683300542022664676899510636194141589070089396944380397037424269618211741016785796593080056803984952095136703312994539737701416015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1050071112003164484144740107996741922477615487056718225674937602077347076084090181481433217567448489980206361207734156825338663797419713217664149395535535397725 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanH0) + ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanP6) / (13 : Rat))) = N3.frac (1050071112003164484144740107996741922477615487056718225674937602077347076084090181481433217567448489980206361207734156825338663797419713217664149395535535397725) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18675885013 : Int) * 1099511627776 - (37351770025 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G009082F04AtanUp - q11EdgeS003G009082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1050071112003164484144740107996741922477615487056718225674937602077347076084090181481433217567448489980206361207734156825338663797419713217664149395535535397725 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanH0) + ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F04AtanUp - q11EdgeS003G009082F04AtanDown)) = N3.frac (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082F04AtanSeries.lo = N3.frac (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_947994ce55b8478e
  have hBridge52 : q11EdgeS003G009082F04AtanSeries.hi = N3.frac (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09c8cc31e6b43577
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanH0) - ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanP6) / (13 : Rat))) = q11EdgeS003G009082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanH0) + ((q11EdgeS003G009082F04AtanDown * q11EdgeS003G009082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G009082F04AtanUp - q11EdgeS003G009082F04AtanDown)) = q11EdgeS003G009082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ccaeb9b65d6d5fd : q11EdgeS003G009082F04AtanShifted.lo = N3.frac (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e57aab9b6d9c7985 : q11EdgeS003G009082F04AtanShifted.hi = N3.frac (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanShifted_exact : atanS q11EdgeS003G009082F04AtanReduced = q11EdgeS003G009082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082F04AtanReduced q11EdgeS003G009082F04AtanRatio q11EdgeS003G009082F04AtanIndex q11EdgeS003G009082F04AtanSeries q11EdgeS003G009082F04AtanShifted
    q11EdgeS003G009082F04AtanIndex_exact q11EdgeS003G009082F04AtanRatio_exact q11EdgeS003G009082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F04AtanSeries.lo = N3.frac (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_947994ce55b8478e
  have hBridge5 : q11EdgeS003G009082F04AtanSeries.hi = N3.frac (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09c8cc31e6b43577
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082F04AtanSeries.lo) = N3.frac (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082F04AtanSeries.hi) = N3.frac (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082F04AtanShifted.lo = N3.frac (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ccaeb9b65d6d5fd
  have hBridge17 : q11EdgeS003G009082F04AtanShifted.hi = N3.frac (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e57aab9b6d9c7985
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082F04AtanSeries.lo) = q11EdgeS003G009082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082F04AtanSeries.hi) = q11EdgeS003G009082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1e242cf4c39f20cc : q11EdgeS003G009082F04AtanPositive.lo = N3.frac (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c7597163249d50a : q11EdgeS003G009082F04AtanPositive.hi = N3.frac (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082F04AtanPositive_exact : atanP q11EdgeS003G009082F04AtanMagnitude = q11EdgeS003G009082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082F04AtanMagnitude q11EdgeS003G009082F04AtanReduced q11EdgeS003G009082F04AtanShifted q11EdgeS003G009082F04AtanPositive
    q11EdgeS003G009082F04AtanReduced_exact q11EdgeS003G009082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F04AtanMagnitude = N3.frac (34763363378211483229621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (34763363378211483229621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33582408924061483229620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082F04AtanShifted.lo = N3.frac (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ccaeb9b65d6d5fd
  have hBridge24 : q11EdgeS003G009082F04AtanShifted.hi = N3.frac (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e57aab9b6d9c7985
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1050071112031288316834536882009258731920822122305207346342206327175437221133355155476460486039112327662705360375913037647811416063084804030558857557859903593309 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F04AtanShifted.hi) = N3.frac (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1050071112003164483762964074942190679064373304334976460594695150933442911172859887611395526725975440715092283198775426502195059937948921407232072941372937741475 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F04AtanShifted.lo) = N3.frac (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082F04AtanPositive.lo = N3.frac (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e242cf4c39f20cc
  have hBridge46 : q11EdgeS003G009082F04AtanPositive.hi = N3.frac (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c7597163249d50a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082F04AtanShifted.hi) = q11EdgeS003G009082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082F04AtanShifted.lo) = q11EdgeS003G009082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082F04AtanValue_exact : atanI q11EdgeS003G009082F04AtanArgument = q11EdgeS003G009082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082F04AtanArgument q11EdgeS003G009082F04AtanMagnitude q11EdgeS003G009082F04AtanPositive q11EdgeS003G009082F04AtanValue
    q11EdgeS003G009082F04AtanMagnitude_exact q11EdgeS003G009082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F04AtanArgument = N3.frac (34763363378211483229621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (34763363378211483229621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34763363378211483229621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082F04AtanPositive.lo = N3.frac (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e242cf4c39f20cc
  have hBridge10 : q11EdgeS003G009082F04AtanPositive.hi = N3.frac (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c7597163249d50a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1689771414752 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 698284754178132968991404433086534059205006943544177500653495905333640063977245405618269432796496980486664914382434753375061247433629654382780339131062564800112748749737951232 rfl
  have hInt13 : (4532132010697660421452725813088981377871098686437393216932799544789380568408908871144769925536308463218906585561669976711348495826408698970474208074058187842091435087786624307 : Int) * 1099511627776 < ((1689771414752 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2250712844475501241703478164785450017026965875736019568192001288184166873203725900876068593379910074690568899348084114597142578988558496218963331374206273599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G009082F04AtanPositive.lo) = N3.frac (1689771414752) 1099511627776 := root129_rdn_cert (1689771414752 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1689771414754 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 698284810422537282628179379510974124465520476245048881233328046971344507948127482504887532899817943162836967939952502988861644441185461940359597490373650105878453218101428223 rfl
  have hInt17 : (4532132010700342519195396369383170803355005306340723215376733225589768132690714107114749341016083948770887884645754985462272845830457095104704618134102532168311251157598124749 : Int) * 1099511627776 ≤ (1689771414754 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2250712788231096928066703218361009951766452343035148187612169146546462429232843823989450493276589112014396845790566364983342181981002688661384073014895188294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G009082F04AtanPositive.hi) = N3.frac (1689771414754) 1099511627776 := root129_rup_cert (1689771414754 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082F04AtanValue.lo = N3.frac (52805356711) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G009082F04AtanValue.hi = N3.frac (844885707377) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689771414752 : Int) * 34359738368 = (52805356711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082F04AtanPositive.lo) = q11EdgeS003G009082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689771414754 : Int) * 549755813888 = (844885707377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082F04AtanPositive.hi) = q11EdgeS003G009082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082F04 : EV := ⟨⟨((7422852943637 : Rat) / 1099511627776), ((7422852943927 : Rat) / 1099511627776)⟩, ⟨((530272778857 : Rat) / 274877906944), ((1060545557735 : Rat) / 549755813888)⟩, ⟨((52805356711 : Rat) / 34359738368), ((844885707377 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G009082F04AtU_exact : edge q11EdgeS003G009082F04U q11EdgeS003G009082Y = q11EdgeS003G009082F04 := by
  refine q11Edge082_exact q11EdgeS003G009082F04U q11EdgeS003G009082Y q11EdgeS003G009082F04LogArgument q11EdgeS003G009082F04AtanArgument q11EdgeS003G009082F04LogValue q11EdgeS003G009082F04AtanValue q11EdgeS003G009082F04
    q11EdgeS003G009082F04LogArgument_exact q11EdgeS003G009082F04AtanArgument_exact q11EdgeS003G009082F04LogValue_exact q11EdgeS003G009082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082F04U = N3.frac (34763363378211483229621) (5053189428987880645000) := rfl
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
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (34763363378211483229621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34763363378211483229621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082F04LogValue.lo = N3.frac (530272778857) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G009082F04LogValue.hi = N3.frac (1060545557735) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (530272778857 : Int) * (274877906944 : Int) = (530272778857 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.lo) = N3.frac (530272778857) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1060545557735 : Int) * (549755813888 : Int) = (1060545557735 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.hi) = N3.frac (1060545557735) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082F04AtanValue.lo = N3.frac (52805356711) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G009082F04AtanValue.hi = N3.frac (844885707377) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((530272778857 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255394871913 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.lo) - (1 : Rat)) = N3.frac (255394871913) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34763363378211483229621 : Int) * (255394871913 : Int) * (1389010133631735152040088698880000 : Int) = (8878384737243396734454802862534973 : Int) * 5053189428987880645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.lo) - (1 : Rat))) = N3.frac (8878384737243396734454802862534973) (1389010133631735152040088698880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (271291041724948271882829824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (52805356711 : Int) * (271291041724948271882829824 : Int) = (97438626891929756719765625 : Int) * 1010637885797576129 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082F04AtanValue.lo) = N3.frac (97438626891929756719765625) (271291041724948271882829824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (271291041724948271882829824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1389010133631735152040088698880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8878384737243396734454802862534973 : Int) * 271291041724948271882829824 + (97438626891929756719765625 : Int) * 1389010133631735152040088698880000) * (1389010133631735152040088698880000 : Int) = (9377270506930077088860002862534973 : Int) * 1389010133631735152040088698880000 * 271291041724948271882829824 := rfl
  have hBridge57 : ((q11EdgeS003G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F04AtanValue.lo)) = N3.frac (9377270506930077088860002862534973) (1389010133631735152040088698880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1060545557735 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (510789743847 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.hi) - (1 : Rat)) = N3.frac (510789743847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34763363378211483229621 : Int) * (510789743847 : Int) * (2778020267263470304080177397760000 : Int) = (17756769475216824099852046872891987 : Int) * 5053189428987880645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.hi) - (1 : Rat))) = N3.frac (17756769475216824099852046872891987) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (844885707377 : Int) * (4340656667599172350125277184 : Int) = (1559018030272721348850859375 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082F04AtanValue.hi) = N3.frac (1559018030272721348850859375) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17756769475216824099852046872891987 : Int) * 4340656667599172350125277184 + (1559018030272721348850859375 : Int) * 2778020267263470304080177397760000) * (2778020267263470304080177397760000 : Int) = (18754541014591365763116596872891987 : Int) * 2778020267263470304080177397760000 * 4340656667599172350125277184 := rfl
  have hBridge77 : ((q11EdgeS003G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F04AtanValue.hi)) = N3.frac (18754541014591365763116596872891987) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1389010133631735152040088698880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7422852943637 : Int) * 1389010133631735152040088698880000 ≤ (9377270506930077088860002862534973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617741944884999253862423931650048 rfl
  have hInt80 : (9377270506930077088860002862534973 : Int) * 1099511627776 < ((7422852943637 : Int)+1) * 1389010133631735152040088698880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771268188746735898177664767229951 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F04AtanValue.lo))) = N3.frac (7422852943637) 1099511627776 := root129_rdn_cert (7422852943637 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2778020267263470304080177397760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7422852943927 : Int)-1) * 2778020267263470304080177397760000 < (18754541014591365763116596872891987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363267158702644091918116991270911 rfl
  have hInt84 : (18754541014591365763116596872891987 : Int) * 1099511627776 ≤ (7422852943927 : Int) * 2778020267263470304080177397760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 414753108560826212162060406489088 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F04AtanValue.hi))) = N3.frac (7422852943927) 1099511627776 := root129_rup_cert (7422852943927 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082F04.g.lo = N3.frac (7422852943637) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7422852943637 : Int) * 1099511627776 = (7422852943637 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F04AtanValue.lo))) = q11EdgeS003G009082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082F04.g.hi = N3.frac (7422852943927) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7422852943927 : Int) * 1099511627776 = (7422852943927 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082F04AtanValue.hi))) = q11EdgeS003G009082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082F04.l.lo = N3.frac (530272778857) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (530272778857 : Int) * 274877906944 = (530272778857 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.lo) = q11EdgeS003G009082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082F04.l.hi = N3.frac (1060545557735) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1060545557735 : Int) * 549755813888 = (1060545557735 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082F04LogValue.hi) = q11EdgeS003G009082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082F04.a.lo = N3.frac (52805356711) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52805356711 : Int) * 34359738368 = (52805356711 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G009082F04AtanValue.lo = q11EdgeS003G009082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082F04.a.hi = N3.frac (844885707377) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844885707377 : Int) * 549755813888 = (844885707377 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G009082F04AtanValue.hi = q11EdgeS003G009082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082F04_exact : edge (q11EdgeS003G009082X + frequencyEdge 4) q11EdgeS003G009082Y = q11EdgeS003G009082F04 := by
  rw [q11EdgeS003G009082F04U_exact]
  exact q11EdgeS003G009082F04AtU_exact

end Li2Lean.P0.Q11Data
end
