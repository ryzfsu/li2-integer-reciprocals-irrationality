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
def q11EdgeS003G009082P02U : Rat := ((9497416233272080004621 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082P02LogArgument : Rat := ((91595568530796748846420928354300563381353641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082P02AtanArgument : Rat := ((9497416233272080004621 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082P02U_exact : q11EdgeS003G009082X - pinnedEdge 2 = q11EdgeS003G009082P02U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (16 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (9497416233272080004621 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 2) = N3.frac (9497416233272080004621) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P02U = N3.frac (9497416233272080004621) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9497416233272080004621 : Int) * 5053189428987880645000 = (9497416233272080004621 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 2) = q11EdgeS003G009082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P02LogArgument_exact : q11EdgeS003G009082P02U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P02LogArgument := by
  have hBridge1 : q11EdgeS003G009082P02U = N3.frac (9497416233272080004621) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9497416233272080004621 : Int) * (9497416233272080004621 : Int) * (25534723405234863247855550288765616025000000 : Int) = (90200915108020024394198428354300563381353641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082P02U * q11EdgeS003G009082P02U) = N3.frac (90200915108020024394198428354300563381353641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02U ^ 2) = (q11EdgeS003G009082P02U * q11EdgeS003G009082P02U) := pow_two q11EdgeS003G009082P02U
  have hBridge8 : (q11EdgeS003G009082P02U ^ 2) = N3.frac (90200915108020024394198428354300563381353641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90200915108020024394198428354300563381353641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (91595568530796748846420928354300563381353641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P02U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (91595568530796748846420928354300563381353641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P02LogArgument = N3.frac (91595568530796748846420928354300563381353641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91595568530796748846420928354300563381353641 : Int) * 25534723405234863247855550288765616025000000 = (91595568530796748846420928354300563381353641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082P02U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P02AtanArgument_exact : q11EdgeS003G009082P02U / q11EdgeS003G009082Y = q11EdgeS003G009082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P02U = N3.frac (9497416233272080004621) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9497416233272080004621 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (9497416233272080004621 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P02U / q11EdgeS003G009082Y) = N3.frac (9497416233272080004621) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P02AtanArgument = N3.frac (9497416233272080004621) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9497416233272080004621 : Int) * 1180954454150000000000 = (9497416233272080004621 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P02U / q11EdgeS003G009082Y) = q11EdgeS003G009082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P02LogK : Int := 2
def q11EdgeS003G009082P02LogDown : Rat := ((123251766641 : Rat) / 137438953472)
def q11EdgeS003G009082P02LogUp : Rat := ((986014133129 : Rat) / 1099511627776)
def q11EdgeS003G009082P02LogY : Rat := ((-14187186831 : Rat) / 260690720113)
theorem q11EdgeS003G009082P02LogK_exact : logRed q11EdgeS003G009082P02LogArgument = q11EdgeS003G009082P02LogK := by
  have hBridge1 : q11EdgeS003G009082P02LogArgument = N3.frac (91595568530796748846420928354300563381353641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5970196397032377840949920761644097284888039 : Int) * 91595568530796748846420928354300563381353641 + (21415682658798130163945463805748559317847078 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P02LogArgument.num = (91595568530796748846420928354300563381353641 : Int) ∧ q11EdgeS003G009082P02LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-5970196397032377840949920761644097284888039) (21415682658798130163945463805748559317847078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91595568530796748846420928354300563381353641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91595568530796748846420928354300563381353641 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91595568530796748846420928354300563381353641 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91595568530796748846420928354300563381353641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (91595568530796748846420928354300563381353641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P02LogArgument / pow2z (2 : Int)) = N3.frac (91595568530796748846420928354300563381353641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91595568530796748846420928354300563381353641 : Int) * 3 ≤ (4 : Int) * 102138893620939452991422201155062464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133768868891367565426426019557348166255939077 rfl
  have hBridge42 : (q11EdgeS003G009082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102138893620939452991422201155062464100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102138893620939452991422201155062464099999999 rfl
  have hInt45 : (2 : Int) * 102138893620939452991422201155062464100000000 ≤ (91595568530796748846420928354300563381353641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70508918350511340556418382752776761944060923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G009082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91595568530796748846420928354300563381353641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G009082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G009082P02LogDown_exact : rdn (q11EdgeS003G009082P02LogArgument / pow2z q11EdgeS003G009082P02LogK) = q11EdgeS003G009082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogArgument = N3.frac (91595568530796748846420928354300563381353641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102138893620939452991422201155062464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91595568530796748846420928354300563381353641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (91595568530796748846420928354300563381353641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P02LogArgument / pow2z q11EdgeS003G009082P02LogK) = N3.frac (91595568530796748846420928354300563381353641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102138893620939452991422201155062464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (986014133128 : Int) * 102138893620939452991422201155062464100000000 ≤ (91595568530796748846420928354300563381353641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60870340025257074747529445132879757414332416 rfl
  have hInt18 : (91595568530796748846420928354300563381353641 : Int) * 1099511627776 < ((986014133128 : Int)+1) * 102138893620939452991422201155062464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41268553595682378243892756022182706685667583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P02LogArgument / pow2z q11EdgeS003G009082P02LogK)) = N3.frac (986014133128) 1099511627776 := root129_rdn_cert (986014133128 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P02LogDown = N3.frac (123251766641) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (986014133128 : Int) * 137438953472 = (123251766641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P02LogArgument / pow2z q11EdgeS003G009082P02LogK)) = q11EdgeS003G009082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P02LogUp_exact : rup (q11EdgeS003G009082P02LogArgument / pow2z q11EdgeS003G009082P02LogK) = q11EdgeS003G009082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogArgument = N3.frac (91595568530796748846420928354300563381353641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102138893620939452991422201155062464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91595568530796748846420928354300563381353641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (91595568530796748846420928354300563381353641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P02LogArgument / pow2z q11EdgeS003G009082P02LogK) = N3.frac (91595568530796748846420928354300563381353641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102138893620939452991422201155062464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((986014133129 : Int)-1) * 102138893620939452991422201155062464100000000 < (91595568530796748846420928354300563381353641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60870340025257074747529445132879757414332415 rfl
  have hInt18 : (91595568530796748846420928354300563381353641 : Int) * 1099511627776 ≤ (986014133129 : Int) * 102138893620939452991422201155062464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41268553595682378243892756022182706685667584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P02LogArgument / pow2z q11EdgeS003G009082P02LogK)) = N3.frac (986014133129) 1099511627776 := root129_rup_cert (986014133129 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P02LogUp = N3.frac (986014133129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (986014133129 : Int) * 1099511627776 = (986014133129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P02LogArgument / pow2z q11EdgeS003G009082P02LogK)) = q11EdgeS003G009082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P02LogY_exact : logCoordinate q11EdgeS003G009082P02LogDown = q11EdgeS003G009082P02LogY := by
  have hBridge1 : q11EdgeS003G009082P02LogDown = N3.frac (123251766641) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((123251766641 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-14187186831 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P02LogDown - (1 : Rat)) = N3.frac (-14187186831) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((123251766641 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (260690720113 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P02LogDown + (1 : Rat)) = N3.frac (260690720113) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14187186831 : Int) * 137438953472 * (260690720113 : Int) = (-14187186831 : Int) * 137438953472 * (260690720113 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P02LogDown - (1 : Rat)) / (q11EdgeS003G009082P02LogDown + (1 : Rat))) = N3.frac (-14187186831) (260690720113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P02LogDown = ((q11EdgeS003G009082P02LogDown - (1 : Rat)) / (q11EdgeS003G009082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P02LogDown = N3.frac (-14187186831) (260690720113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt23 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14187186831 : Int) * 260690720113 = (-14187186831 : Int) * 260690720113 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P02LogDown = q11EdgeS003G009082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P02LogH0 : Rat := ((558657647755249954851609371413840540874089637910754336959323102690360238443362857415331421112278763763988307264264588 : Rat) / 558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865)
def q11EdgeS003G009082P02LogH1 : Rat := ((8226933798602075937947629104242198073177913458816304786184385867216433860977355221882355344929 : Rat) / 24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755)
def q11EdgeS003G009082P02LogH2 : Rat := ((24219437529351833448882782062655909571040025765093072244216901041078368 : Rat) / 120840958079930804081740744106268595150094691751317533533989476242354465)
def q11EdgeS003G009082P02LogH3 : Rat := ((50920968796201754867612454611298972174295506295 : Rat) / 355625596419159597238570648949169354735033366797)
def q11EdgeS003G009082P02LogH4 : Rat := ((749367653514978828463508 : Rat) / 6728005503750415770544131)
def q11EdgeS003G009082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P02LogP1 : Rat := ((201276270177699822561 : Rat) / 67959651553034502732769)
def q11EdgeS003G009082P02LogP2 : Rat := ((40512136936646414961057081878210884598721 : Rat) / 4618514239209864899202216220119082529026407361)
def q11EdgeS003G009082P02LogP3 : Rat := ((8154131819536416257442766734507500300181532456001569387544481 : Rat) / 313872618389430659952573361314983364026219978574850736451920717512609)
def q11EdgeS003G009082P02LogP4 : Rat := ((1641233239173590770936065069027165291779315374693847553991679014470053717194835841 : Rat) / 21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321)
def q11EdgeS003G009082P02LogP5 : Rat := ((330341304872525088262797939843646317244479751010032161669224703112513667038407318332453873611223208801 : Rat) / 1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849)
def q11EdgeS003G009082P02LogP6 : Rat := ((66489865730376266507373662003733571581817865031413172292058697693868636543044154826071350467239333353327936772102753559361 : Rat) / 98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881)
theorem q11EdgeS003G009082P02LogH6_exact : hsum (q11EdgeS003G009082P02LogY ^ 2) 6 0 = q11EdgeS003G009082P02LogH6 := by
  have hBridge1 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt2 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge6 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge8 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P02LogH5_exact : hsum (q11EdgeS003G009082P02LogY ^ 2) 5 1 = q11EdgeS003G009082P02LogH5 := by
  have hBridge1 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt2 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge6 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge8 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201276270177699822561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 67959651553034502732769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH6)) = q11EdgeS003G009082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 5 0 q11EdgeS003G009082P02LogH6 q11EdgeS003G009082P02LogH5 q11EdgeS003G009082P02LogH6_exact hBridge32
theorem q11EdgeS003G009082P02LogH4_exact : hsum (q11EdgeS003G009082P02LogY ^ 2) 4 2 = q11EdgeS003G009082P02LogH4 := by
  have hBridge1 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt2 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge6 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge8 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogH4 = N3.frac (749367653514978828463508) (6728005503750415770544131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (747556167083379530060459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201276270177699822561 : Int) * (1 : Int) * (747556167083379530060459 : Int) = (201276270177699822561 : Int) * 67959651553034502732769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH5) = N3.frac (201276270177699822561) (747556167083379530060459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (747556167083379530060459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6728005503750415770544131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 747556167083379530060459 + (201276270177699822561 : Int) * 9) * (6728005503750415770544131 : Int) = (749367653514978828463508 : Int) * 9 * 747556167083379530060459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH5)) = N3.frac (749367653514978828463508) (6728005503750415770544131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6728005503750415770544131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6728005503750415770544131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (749367653514978828463508 : Int) * 6728005503750415770544131 = (749367653514978828463508 : Int) * 6728005503750415770544131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH5)) = q11EdgeS003G009082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 4 1 q11EdgeS003G009082P02LogH5 q11EdgeS003G009082P02LogH4 q11EdgeS003G009082P02LogH5_exact hBridge32
theorem q11EdgeS003G009082P02LogH3_exact : hsum (q11EdgeS003G009082P02LogY ^ 2) 3 3 = q11EdgeS003G009082P02LogH3 := by
  have hBridge1 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt2 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge6 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge8 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogH3 = N3.frac (50920968796201754867612454611298972174295506295) (355625596419159597238570648949169354735033366797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P02LogH4 = N3.frac (749367653514978828463508) (6728005503750415770544131) := rfl
  have hInt19 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6728005503750415770544131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50803656631308513891224378421309907819290480971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201276270177699822561 : Int) * (749367653514978828463508 : Int) * (50803656631308513891224378421309907819290480971 : Int) = (16758880699034425198296598569866336429289332 : Int) * 67959651553034502732769 * 6728005503750415770544131 := rfl
  have hBridge23 : ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH4) = N3.frac (16758880699034425198296598569866336429289332) (50803656631308513891224378421309907819290480971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50803656631308513891224378421309907819290480971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355625596419159597238570648949169354735033366797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50803656631308513891224378421309907819290480971 + (16758880699034425198296598569866336429289332 : Int) * 7) * (355625596419159597238570648949169354735033366797 : Int) = (50920968796201754867612454611298972174295506295 : Int) * 7 * 50803656631308513891224378421309907819290480971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH4)) = N3.frac (50920968796201754867612454611298972174295506295) (355625596419159597238570648949169354735033366797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355625596419159597238570648949169354735033366797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355625596419159597238570648949169354735033366797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50920968796201754867612454611298972174295506295 : Int) * 355625596419159597238570648949169354735033366797 = (50920968796201754867612454611298972174295506295 : Int) * 355625596419159597238570648949169354735033366797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH4)) = q11EdgeS003G009082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 3 2 q11EdgeS003G009082P02LogH4 q11EdgeS003G009082P02LogH3 q11EdgeS003G009082P02LogH4_exact hBridge32
theorem q11EdgeS003G009082P02LogH2_exact : hsum (q11EdgeS003G009082P02LogY ^ 2) 2 4 = q11EdgeS003G009082P02LogH2 := by
  have hBridge1 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt2 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge6 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge8 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogH2 = N3.frac (24219437529351833448882782062655909571040025765093072244216901041078368) (120840958079930804081740744106268595150094691751317533533989476242354465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P02LogH3 = N3.frac (50920968796201754867612454611298972174295506295) (355625596419159597238570648949169354735033366797) := rfl
  have hInt19 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355625596419159597238570648949169354735033366797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24168191615986160816348148821253719030018938350263506706797895248470893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201276270177699822561 : Int) * (50920968796201754867612454611298972174295506295 : Int) * (24168191615986160816348148821253719030018938350263506706797895248470893 : Int) = (10249182673134526506926648280438108204217482965913107483801158521495 : Int) * 67959651553034502732769 * 355625596419159597238570648949169354735033366797 := rfl
  have hBridge23 : ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH3) = N3.frac (10249182673134526506926648280438108204217482965913107483801158521495) (24168191615986160816348148821253719030018938350263506706797895248470893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24168191615986160816348148821253719030018938350263506706797895248470893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120840958079930804081740744106268595150094691751317533533989476242354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24168191615986160816348148821253719030018938350263506706797895248470893 + (10249182673134526506926648280438108204217482965913107483801158521495 : Int) * 5) * (120840958079930804081740744106268595150094691751317533533989476242354465 : Int) = (24219437529351833448882782062655909571040025765093072244216901041078368 : Int) * 5 * 24168191615986160816348148821253719030018938350263506706797895248470893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH3)) = N3.frac (24219437529351833448882782062655909571040025765093072244216901041078368) (120840958079930804081740744106268595150094691751317533533989476242354465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120840958079930804081740744106268595150094691751317533533989476242354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120840958079930804081740744106268595150094691751317533533989476242354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24219437529351833448882782062655909571040025765093072244216901041078368 : Int) * 120840958079930804081740744106268595150094691751317533533989476242354465 = (24219437529351833448882782062655909571040025765093072244216901041078368 : Int) * 120840958079930804081740744106268595150094691751317533533989476242354465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH3)) = q11EdgeS003G009082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 2 3 q11EdgeS003G009082P02LogH3 q11EdgeS003G009082P02LogH2 q11EdgeS003G009082P02LogH3_exact hBridge32
theorem q11EdgeS003G009082P02LogH1_exact : hsum (q11EdgeS003G009082P02LogY ^ 2) 1 5 = q11EdgeS003G009082P02LogH1 := by
  have hBridge1 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt2 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge6 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge8 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogH1 = N3.frac (8226933798602075937947629104242198073177913458816304786184385867216433860977355221882355344929) (24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P02LogH2 = N3.frac (24219437529351833448882782062655909571040025765093072244216901041078368) (120840958079930804081740744106268595150094691751317533533989476242354465) := rfl
  have hInt19 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120840958079930804081740744106268595150094691751317533533989476242354465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8212309404446946711030392883020195724753498783450683674223858624862568656790982375385268963585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201276270177699822561 : Int) * (24219437529351833448882782062655909571040025765093072244216901041078368 : Int) * (8212309404446946711030392883020195724753498783450683674223858624862568656790982375385268963585 : Int) = (4874798051709742305745407074000782808138225121873703986842414117955068062124282165695460448 : Int) * 67959651553034502732769 * 120840958079930804081740744106268595150094691751317533533989476242354465 := rfl
  have hBridge23 : ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH2) = N3.frac (4874798051709742305745407074000782808138225121873703986842414117955068062124282165695460448) (8212309404446946711030392883020195724753498783450683674223858624862568656790982375385268963585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8212309404446946711030392883020195724753498783450683674223858624862568656790982375385268963585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8212309404446946711030392883020195724753498783450683674223858624862568656790982375385268963585 + (4874798051709742305745407074000782808138225121873703986842414117955068062124282165695460448 : Int) * 3) * (24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755 : Int) = (8226933798602075937947629104242198073177913458816304786184385867216433860977355221882355344929 : Int) * 3 * 8212309404446946711030392883020195724753498783450683674223858624862568656790982375385268963585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH2)) = N3.frac (8226933798602075937947629104242198073177913458816304786184385867216433860977355221882355344929) (24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8226933798602075937947629104242198073177913458816304786184385867216433860977355221882355344929 : Int) * 24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755 = (8226933798602075937947629104242198073177913458816304786184385867216433860977355221882355344929 : Int) * 24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH2)) = q11EdgeS003G009082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 1 4 q11EdgeS003G009082P02LogH2 q11EdgeS003G009082P02LogH1 q11EdgeS003G009082P02LogH2_exact hBridge32
theorem q11EdgeS003G009082P02LogH0_exact : hsum (q11EdgeS003G009082P02LogY ^ 2) 0 6 = q11EdgeS003G009082P02LogH0 := by
  have hBridge1 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt2 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge6 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge8 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P02LogH0 = N3.frac (558657647755249954851609371413840540874089637910754336959323102690360238443362857415331421112278763763988307264264588) (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P02LogH1 = N3.frac (8226933798602075937947629104242198073177913458816304786184385867216433860977355221882355344929) (24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755) := rfl
  have hInt19 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201276270177699822561 : Int) * (8226933798602075937947629104242198073177913458816304786184385867216433860977355221882355344929 : Int) * (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 : Int) = (551962183327160578426510948488284047701638479115225252520737287064233167690779005868123675869811288013544417047723 : Int) * 67959651553034502732769 * 24636928213340840133091178649060587174260496350352051022671575874587705970372947126155806890755 := rfl
  have hBridge23 : ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH1) = N3.frac (551962183327160578426510948488284047701638479115225252520737287064233167690779005868123675869811288013544417047723) (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 + (551962183327160578426510948488284047701638479115225252520737287064233167690779005868123675869811288013544417047723 : Int) * 1) * (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 : Int) = (558657647755249954851609371413840540874089637910754336959323102690360238443362857415331421112278763763988307264264588 : Int) * 1 * 558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH1)) = N3.frac (558657647755249954851609371413840540874089637910754336959323102690360238443362857415331421112278763763988307264264588) (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (558657647755249954851609371413840540874089637910754336959323102690360238443362857415331421112278763763988307264264588 : Int) * 558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 = (558657647755249954851609371413840540874089637910754336959323102690360238443362857415331421112278763763988307264264588 : Int) * 558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P02LogY ^ 2) * q11EdgeS003G009082P02LogH1)) = q11EdgeS003G009082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 0 5 q11EdgeS003G009082P02LogH1 q11EdgeS003G009082P02LogH0 q11EdgeS003G009082P02LogH1_exact hBridge32
theorem q11EdgeS003G009082P02LogP0_exact : (q11EdgeS003G009082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P02LogP0 := by
  have hBridge1 : q11EdgeS003G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P02LogP1_exact : (q11EdgeS003G009082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P02LogP1 := by
  have hBridge1 : q11EdgeS003G009082P02LogP1 = N3.frac (201276270177699822561) (67959651553034502732769) := rfl
  have hBridge2 : q11EdgeS003G009082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt4 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge8 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge10 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (201276270177699822561 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 1 * 67959651553034502732769 := rfl
  have hBridge15 : (q11EdgeS003G009082P02LogP0 * (q11EdgeS003G009082P02LogY ^ 2)) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201276270177699822561 : Int) * 67959651553034502732769 = (201276270177699822561 : Int) * 67959651553034502732769 := rfl
  have hBridge19 : (q11EdgeS003G009082P02LogP0 * (q11EdgeS003G009082P02LogY ^ 2)) = q11EdgeS003G009082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 0 q11EdgeS003G009082P02LogP0 q11EdgeS003G009082P02LogP1 q11EdgeS003G009082P02LogP0_exact hBridge19
theorem q11EdgeS003G009082P02LogP2_exact : (q11EdgeS003G009082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P02LogP2 := by
  have hBridge1 : q11EdgeS003G009082P02LogP2 = N3.frac (40512136936646414961057081878210884598721) (4618514239209864899202216220119082529026407361) := rfl
  have hBridge2 : q11EdgeS003G009082P02LogP1 = N3.frac (201276270177699822561) (67959651553034502732769) := rfl
  have hBridge3 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt4 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge8 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge10 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge9.trans hBridge8
  have hInt11 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4618514239209864899202216220119082529026407361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201276270177699822561 : Int) * (201276270177699822561 : Int) * (4618514239209864899202216220119082529026407361 : Int) = (40512136936646414961057081878210884598721 : Int) * 67959651553034502732769 * 67959651553034502732769 := rfl
  have hBridge15 : (q11EdgeS003G009082P02LogP1 * (q11EdgeS003G009082P02LogY ^ 2)) = N3.frac (40512136936646414961057081878210884598721) (4618514239209864899202216220119082529026407361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4618514239209864899202216220119082529026407361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4618514239209864899202216220119082529026407361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40512136936646414961057081878210884598721 : Int) * 4618514239209864899202216220119082529026407361 = (40512136936646414961057081878210884598721 : Int) * 4618514239209864899202216220119082529026407361 := rfl
  have hBridge19 : (q11EdgeS003G009082P02LogP1 * (q11EdgeS003G009082P02LogY ^ 2)) = q11EdgeS003G009082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 1 q11EdgeS003G009082P02LogP1 q11EdgeS003G009082P02LogP2 q11EdgeS003G009082P02LogP1_exact hBridge19
theorem q11EdgeS003G009082P02LogP3_exact : (q11EdgeS003G009082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P02LogP3 := by
  have hBridge1 : q11EdgeS003G009082P02LogP3 = N3.frac (8154131819536416257442766734507500300181532456001569387544481) (313872618389430659952573361314983364026219978574850736451920717512609) := rfl
  have hBridge2 : q11EdgeS003G009082P02LogP2 = N3.frac (40512136936646414961057081878210884598721) (4618514239209864899202216220119082529026407361) := rfl
  have hBridge3 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt4 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge8 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge10 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge9.trans hBridge8
  have hInt11 : (4618514239209864899202216220119082529026407361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (313872618389430659952573361314983364026219978574850736451920717512609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40512136936646414961057081878210884598721 : Int) * (201276270177699822561 : Int) * (313872618389430659952573361314983364026219978574850736451920717512609 : Int) = (8154131819536416257442766734507500300181532456001569387544481 : Int) * 4618514239209864899202216220119082529026407361 * 67959651553034502732769 := rfl
  have hBridge15 : (q11EdgeS003G009082P02LogP2 * (q11EdgeS003G009082P02LogY ^ 2)) = N3.frac (8154131819536416257442766734507500300181532456001569387544481) (313872618389430659952573361314983364026219978574850736451920717512609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (313872618389430659952573361314983364026219978574850736451920717512609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (313872618389430659952573361314983364026219978574850736451920717512609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8154131819536416257442766734507500300181532456001569387544481 : Int) * 313872618389430659952573361314983364026219978574850736451920717512609 = (8154131819536416257442766734507500300181532456001569387544481 : Int) * 313872618389430659952573361314983364026219978574850736451920717512609 := rfl
  have hBridge19 : (q11EdgeS003G009082P02LogP2 * (q11EdgeS003G009082P02LogY ^ 2)) = q11EdgeS003G009082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 2 q11EdgeS003G009082P02LogP2 q11EdgeS003G009082P02LogP3 q11EdgeS003G009082P02LogP2_exact hBridge19
theorem q11EdgeS003G009082P02LogP4_exact : (q11EdgeS003G009082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P02LogP4 := by
  have hBridge1 : q11EdgeS003G009082P02LogP4 = N3.frac (1641233239173590770936065069027165291779315374693847553991679014470053717194835841) (21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321) := rfl
  have hBridge2 : q11EdgeS003G009082P02LogP3 = N3.frac (8154131819536416257442766734507500300181532456001569387544481) (313872618389430659952573361314983364026219978574850736451920717512609) := rfl
  have hBridge3 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt4 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge8 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge10 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge9.trans hBridge8
  have hInt11 : (313872618389430659952573361314983364026219978574850736451920717512609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8154131819536416257442766734507500300181532456001569387544481 : Int) * (201276270177699822561 : Int) * (21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321 : Int) = (1641233239173590770936065069027165291779315374693847553991679014470053717194835841 : Int) * 313872618389430659952573361314983364026219978574850736451920717512609 * 67959651553034502732769 := rfl
  have hBridge15 : (q11EdgeS003G009082P02LogP3 * (q11EdgeS003G009082P02LogY ^ 2)) = N3.frac (1641233239173590770936065069027165291779315374693847553991679014470053717194835841) (21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1641233239173590770936065069027165291779315374693847553991679014470053717194835841 : Int) * 21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321 = (1641233239173590770936065069027165291779315374693847553991679014470053717194835841 : Int) * 21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321 := rfl
  have hBridge19 : (q11EdgeS003G009082P02LogP3 * (q11EdgeS003G009082P02LogY ^ 2)) = q11EdgeS003G009082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 3 q11EdgeS003G009082P02LogP3 q11EdgeS003G009082P02LogP4 q11EdgeS003G009082P02LogP3_exact hBridge19
theorem q11EdgeS003G009082P02LogP5_exact : (q11EdgeS003G009082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P02LogP5 := by
  have hBridge1 : q11EdgeS003G009082P02LogP5 = N3.frac (330341304872525088262797939843646317244479751010032161669224703112513667038407318332453873611223208801) (1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849) := rfl
  have hBridge2 : q11EdgeS003G009082P02LogP4 = N3.frac (1641233239173590770936065069027165291779315374693847553991679014470053717194835841) (21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321) := rfl
  have hBridge3 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt4 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge8 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge10 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge9.trans hBridge8
  have hInt11 : (21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1641233239173590770936065069027165291779315374693847553991679014470053717194835841 : Int) * (201276270177699822561 : Int) * (1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849 : Int) = (330341304872525088262797939843646317244479751010032161669224703112513667038407318332453873611223208801 : Int) * 21330673777784277171507513981870638246112983853118658894087944480162515991664889286714984321 * 67959651553034502732769 := rfl
  have hBridge15 : (q11EdgeS003G009082P02LogP4 * (q11EdgeS003G009082P02LogY ^ 2)) = N3.frac (330341304872525088262797939843646317244479751010032161669224703112513667038407318332453873611223208801) (1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (330341304872525088262797939843646317244479751010032161669224703112513667038407318332453873611223208801 : Int) * 1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849 = (330341304872525088262797939843646317244479751010032161669224703112513667038407318332453873611223208801 : Int) * 1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849 := rfl
  have hBridge19 : (q11EdgeS003G009082P02LogP4 * (q11EdgeS003G009082P02LogY ^ 2)) = q11EdgeS003G009082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 4 q11EdgeS003G009082P02LogP4 q11EdgeS003G009082P02LogP5 q11EdgeS003G009082P02LogP4_exact hBridge19
theorem q11EdgeS003G009082P02LogP6_exact : (q11EdgeS003G009082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P02LogP6 := by
  have hBridge1 : q11EdgeS003G009082P02LogP6 = N3.frac (66489865730376266507373662003733571581817865031413172292058697693868636543044154826071350467239333353327936772102753559361) (98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881) := rfl
  have hBridge2 : q11EdgeS003G009082P02LogP5 = N3.frac (330341304872525088262797939843646317244479751010032161669224703112513667038407318332453873611223208801) (1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849) := rfl
  have hBridge3 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hInt4 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge8 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge10 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge9.trans hBridge8
  have hInt11 : (1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330341304872525088262797939843646317244479751010032161669224703112513667038407318332453873611223208801 : Int) * (201276270177699822561 : Int) * (98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881 : Int) = (66489865730376266507373662003733571581817865031413172292058697693868636543044154826071350467239333353327936772102753559361 : Int) * 1449625157329669595514760676533382485263345453069192497939746403644924689027719684180424149185477798638895487914849 * 67959651553034502732769 := rfl
  have hBridge15 : (q11EdgeS003G009082P02LogP5 * (q11EdgeS003G009082P02LogY ^ 2)) = N3.frac (66489865730376266507373662003733571581817865031413172292058697693868636543044154826071350467239333353327936772102753559361) (98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66489865730376266507373662003733571581817865031413172292058697693868636543044154826071350467239333353327936772102753559361 : Int) * 98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881 = (66489865730376266507373662003733571581817865031413172292058697693868636543044154826071350467239333353327936772102753559361 : Int) * 98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881 := rfl
  have hBridge19 : (q11EdgeS003G009082P02LogP5 * (q11EdgeS003G009082P02LogY ^ 2)) = q11EdgeS003G009082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02LogY ^ 2) 5 q11EdgeS003G009082P02LogP5 q11EdgeS003G009082P02LogP6 q11EdgeS003G009082P02LogP5_exact hBridge19
def q11EdgeS003G009082P02LogPositive : QI := ⟨((10972298525 : Rat) / 8589934592), ((702227105601 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082P02LogPositive_exact : logPos q11EdgeS003G009082P02LogArgument q11EdgeS003G009082P02LogK = q11EdgeS003G009082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P02LogArgument q11EdgeS003G009082P02LogK q11EdgeS003G009082P02LogDown q11EdgeS003G009082P02LogUp q11EdgeS003G009082P02LogY q11EdgeS003G009082P02LogH0 q11EdgeS003G009082P02LogP6 q11EdgeS003G009082P02LogPositive
    q11EdgeS003G009082P02LogDown_exact q11EdgeS003G009082P02LogUp_exact q11EdgeS003G009082P02LogY_exact q11EdgeS003G009082P02LogH0_exact q11EdgeS003G009082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P02LogDown = N3.frac (123251766641) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G009082P02LogUp = N3.frac (986014133129) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G009082P02LogY = N3.frac (-14187186831) (260690720113) := rfl
  have hBridge7 : q11EdgeS003G009082P02LogH0 = N3.frac (558657647755249954851609371413840540874089637910754336959323102690360238443362857415331421112278763763988307264264588) (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865) := rfl
  have hBridge8 : q11EdgeS003G009082P02LogP6 = N3.frac (66489865730376266507373662003733571581817865031413172292058697693868636543044154826071350467239333353327936772102753559361) (98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (123251766641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123251766640 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (260690720113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260690720112 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14187186831 : Int) * 1 < (0 : Int) * 260690720113 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14187186830 rfl
  have hBridge16 : q11EdgeS003G009082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082P02LogY) = N3.frac (14187186831) (260690720113) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14187186831) (260690720113))
  have hInt18 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14187186831 : Int) * (558657647755249954851609371413840540874089637910754336959323102690360238443362857415331421112278763763988307264264588 : Int) * (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 : Int) = (-7925780423270718870584097033278626372622801740081012282585445305162739445489697470077320635104636649673414904857556199773240628 : Int) * 260690720113 * 558105685571922794273182860465352256826387999431639111706802365403296005275672078409463297436408952475974762847216865 := rfl
  have hBridge22 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0) = N3.frac (-7925780423270718870584097033278626372622801740081012282585445305162739445489697470077320635104636649673414904857556199773240628) (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7925780423270718870584097033278626372622801740081012282585445305162739445489697470077320635104636649673414904857556199773240628 : Int) * (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 : Int) = (-15851560846541437741168194066557252745245603480162024565170890610325478890979394940154641270209273299346829809715112399546481256 : Int) * 1 * 145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) = N3.frac (-15851560846541437741168194066557252745245603480162024565170890610325478890979394940154641270209273299346829809715112399546481256) (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25682212346269286787216097495001330932707204940030213107887944760905168309170083474663506447765343881625793294994234373830741072254144321438804837553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14187186831 : Int) * (66489865730376266507373662003733571581817865031413172292058697693868636543044154826071350467239333353327936772102753559361 : Int) * (25682212346269286787216097495001330932707204940030213107887944760905168309170083474663506447765343881625793294994234373830741072254144321438804837553 : Int) = (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991 : Int) * 260690720113 * 98516020574637165689220152417084327779587535378845942847825013560517005656479301739169485401088278214517255760979080777559342904073986881 := rfl
  have hBridge32 : ((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) = N3.frac (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991) (25682212346269286787216097495001330932707204940030213107887944760905168309170083474663506447765343881625793294994234373830741072254144321438804837553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (260690720113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14187186831 : Int) * (-14187186831 : Int) * (67959651553034502732769 : Int) = (201276270177699822561 : Int) * 260690720113 * 260690720113 := rfl
  have hBridge37 : (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) = N3.frac (201276270177699822561) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082P02LogY ^ 2) = (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogY) := pow_two q11EdgeS003G009082P02LogY
  have hBridge39 : (q11EdgeS003G009082P02LogY ^ 2) = N3.frac (201276270177699822561) (67959651553034502732769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 67959651553034502732769 - (201276270177699822561 : Int) * 1) * (67959651553034502732769 : Int) = (67758375282856802910208 : Int) * 1 * 67959651553034502732769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2)) = N3.frac (67758375282856802910208) (67959651553034502732769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25682212346269286787216097495001330932707204940030213107887944760905168309170083474663506447765343881625793294994234373830741072254144321438804837553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (67959651553034502732769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25606149273654283930638265578721466465010428711397225701968378259150665811320035096762718550691059586160173212094438286719325966716063586910413520896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (67758375282856802910208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991 : Int) * 67959651553034502732769 * (25606149273654283930638265578721466465010428711397225701968378259150665811320035096762718550691059586160173212094438286719325966716063586910413520896 : Int) = (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991 : Int) * 25682212346269286787216097495001330932707204940030213107887944760905168309170083474663506447765343881625793294994234373830741072254144321438804837553 * (67758375282856802910208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))) = N3.frac (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991) (25606149273654283930638265578721466465010428711397225701968378259150665811320035096762718550691059586160173212094438286719325966716063586910413520896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25606149273654283930638265578721466465010428711397225701968378259150665811320035096762718550691059586160173212094438286719325966716063586910413520896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991 : Int) * (12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448 : Int) = (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991 : Int) * 1 * 25606149273654283930638265578721466465010428711397225701968378259150665811320035096762718550691059586160173212094438286719325966716063586910413520896 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2)))) = N3.frac (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991) (12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G009082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G009082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G009082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((986014133129 : Int) * 137438953472 - (123251766641 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G009082P02LogUp - q11EdgeS003G009082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (986014133128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (123251766641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (986014133128 : Int) = (1 : Int) * 1099511627776 * (123251766641 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082P02LogUp - q11EdgeS003G009082P02LogDown) / q11EdgeS003G009082P02LogDown) = N3.frac (1) (986014133128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15851560846541437741168194066557252745245603480162024565170890610325478890979394940154641270209273299346829809715112399546481256 : Int) * 12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448 - (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991 : Int) * 145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745) * (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) = (-537038004329497370019381165002805160206378217645869604067103772406842029650820642809414341972044526752114337243238538688864619428058871034584511902159 : Int) * 145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 * 12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) = N3.frac (-537038004329497370019381165002805160206378217645869604067103772406842029650820642809414341972044526752114337243238538688864619428058871034584511902159) (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-537038004329497370019381165002805160206378217645869604067103772406842029650820642809414341972044526752114337243238538688864619428058871034584511902159 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480) * (470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 : Int) = (600458298938013802153680201530866781454777352130226717291158904050293708845618498238891889967257884930736859205680502218587996965457347327762799232457900969462345057 : Int) * 4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) + ((q11EdgeS003G009082P02LogK : Rat) * L2.lo)) = N3.frac (600458298938013802153680201530866781454777352130226717291158904050293708845618498238891889967257884930736859205680502218587996965457347327762799232457900969462345057) (470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15851560846541437741168194066557252745245603480162024565170890610325478890979394940154641270209273299346829809715112399546481256 : Int) * 12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448 + (943304147484952364868357981975613999578162253814200359261829241801463189807401397999964558815203567075553174597576833476204755974991 : Int) * 145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745) * (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) = (-537038004329496643675187601589484211570732096423089928882168335472565398042304455682758190272968066779404049536491890512920179293897094356922411159089 : Int) * 145492973070904107493115192339241878118280807592575434746781957157556993279011201200610386682540956645721855258255362734728305745 * 12803074636827141965319132789360733232505214355698612850984189129575332905660017548381359275345529793080086606047219143359662983358031793455206760448 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) = N3.frac (-537038004329496643675187601589484211570732096423089928882168335472565398042304455682758190272968066779404049536491890512920179293897094356922411159089) (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (986014133128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-537038004329496643675187601589484211570732096423089928882168335472565398042304455682758190272968066779404049536491890512920179293897094356922411159089 : Int) * 986014133128 + (1 : Int) * 4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480) * (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) = (-537038004324497543186088866942804225200669747591476856175331695595362113664427812439642630973973686411088630792700456699746959958198892783960299834929 : Int) * 4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 * 986014133128 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) + ((q11EdgeS003G009082P02LogUp - q11EdgeS003G009082P02LogDown) / q11EdgeS003G009082P02LogDown)) = N3.frac (-537038004324497543186088866942804225200669747591476856175331695595362113664427812439642630973973686411088630792700456699746959958198892783960299834929) (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-537038004324497543186088866942804225200669747591476856175331695595362113664427812439642630973973686411088630792700456699746959958198892783960299834929 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480) * (470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 : Int) = (600458298938490622798359334519830655729889904992603932913183544311502037844341590890215658328867253622493999660216381347024021264746701365144081329741806426096915103 : Int) * 4929183735178449656647866123903882294514507526943965947628912814886503168679106756126823321008028970335833343328179370193470248592842240480254602772480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) + ((q11EdgeS003G009082P02LogUp - q11EdgeS003G009082P02LogDown) / q11EdgeS003G009082P02LogDown)) + ((q11EdgeS003G009082P02LogK : Rat) * L2.hi)) = N3.frac (600458298938490622798359334519830655729889904992603932913183544311502037844341590890215658328867253622493999660216381347024021264746701365144081329741806426096915103) (470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1404454211200 : Int) * 470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 ≤ (600458298938013802153680201530866781454777352130226717291158904050293708845618498238891889967257884930736859205680502218587996965457347327762799232457900969462345057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277383899486674352789213573986448494670928474558301323607887623855523505138191350533264949591789528045032894436340402089235301385847471209212508325751481160257503232 rfl
  have hInt115 : (600458298938013802153680201530866781454777352130226717291158904050293708845618498238891889967257884930736859205680502218587996965457347327762799232457900969462345057 : Int) * 1099511627776 < ((1404454211200 : Int)+1) * 470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192699693422037047876819801172231686309230095439864374217440517822953130668760816608346466367380715250239297882402289922928838227575136258463139674248518839742496767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) + ((q11EdgeS003G009082P02LogK : Rat) * L2.lo))) = N3.frac (1404454211200) 1099511627776 := root129_rdn_cert (1404454211200 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1404454211202 : Int)-1) * 470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 < (600458298938490622798359334519830655729889904992603932913183544311502037844341590890215658328867253622493999660216381347024021264746701365144081329741806426096915103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331570149766318178039229846716183357013990362066984196164555128212018695869099335863139090958244379587565685219474956466598619441075894880010937356516171231608700927 rfl
  have hInt119 : (600458298938490622798359334519830655729889904992603932913183544311502037844341590890215658328867253622493999660216381347024021264746701365144081329741806426096915103 : Int) * 1099511627776 ≤ (1404454211202 : Int) * 470083592908711400666033375158680180980158569998165697825328141678476635806952167141611415959170243295272192318742692012164139613422607467675648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138513443142393222626803528442496823966168207931181501660773013466457939937852831278472325000925863707706507099267735545565520172346712587664710643483828768391299072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) + ((q11EdgeS003G009082P02LogUp - q11EdgeS003G009082P02LogDown) / q11EdgeS003G009082P02LogDown)) + ((q11EdgeS003G009082P02LogK : Rat) * L2.hi))) = N3.frac (1404454211202) 1099511627776 := root129_rup_cert (1404454211202 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082P02LogPositive.lo = N3.frac (10972298525) (8589934592) := rfl
  have hBridge122 : q11EdgeS003G009082P02LogPositive.hi = N3.frac (702227105601) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1404454211200 : Int) * 8589934592 = (10972298525 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) + ((q11EdgeS003G009082P02LogK : Rat) * L2.lo))) = q11EdgeS003G009082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1404454211202 : Int) * 549755813888 = (702227105601 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082P02LogY * q11EdgeS003G009082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P02LogY) * q11EdgeS003G009082P02LogP6) / ((1 : Rat) - (q11EdgeS003G009082P02LogY ^ 2))))) + ((q11EdgeS003G009082P02LogUp - q11EdgeS003G009082P02LogDown) / q11EdgeS003G009082P02LogDown)) + ((q11EdgeS003G009082P02LogK : Rat) * L2.hi))) = q11EdgeS003G009082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082P02LogValue : QI := ⟨((10972298525 : Rat) / 8589934592), ((702227105601 : Rat) / 549755813888)⟩
theorem q11EdgeS003G009082P02LogValue_exact : logI q11EdgeS003G009082P02LogArgument = q11EdgeS003G009082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P02LogArgument q11EdgeS003G009082P02LogK q11EdgeS003G009082P02LogPositive q11EdgeS003G009082P02LogValue q11EdgeS003G009082P02LogK_exact q11EdgeS003G009082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P02LogArgument = N3.frac (91595568530796748846420928354300563381353641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (91595568530796748846420928354300563381353641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91595568530796748846420928354300563381353640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P02LogPositive.lo = N3.frac (10972298525) (8589934592) := rfl
  have hBridge10 : q11EdgeS003G009082P02LogPositive.hi = N3.frac (702227105601) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G009082P02LogValue.lo = N3.frac (10972298525) (8589934592) := rfl
  have hBridge12 : q11EdgeS003G009082P02LogValue.hi = N3.frac (702227105601) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10972298525 : Int) * 8589934592 = (10972298525 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS003G009082P02LogPositive.lo = q11EdgeS003G009082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (702227105601 : Int) * 549755813888 = (702227105601 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G009082P02LogPositive.hi = q11EdgeS003G009082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P02AtanMagnitude : Rat := ((9497416233272080004621 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082P02AtanReduced : Rat := ((1180954454150000000000 : Rat) / 9497416233272080004621)
def q11EdgeS003G009082P02AtanRatio : Rat := ((1180954454150000000000 : Rat) / 9497416233272080004621)
def q11EdgeS003G009082P02AtanDown : Rat := ((136718568747 : Rat) / 1099511627776)
def q11EdgeS003G009082P02AtanUp : Rat := ((34179642187 : Rat) / 274877906944)
def q11EdgeS003G009082P02AtanIndex : Nat := 0
theorem q11EdgeS003G009082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P02AtanArgument = q11EdgeS003G009082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P02AtanArgument = N3.frac (9497416233272080004621) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (9497416233272080004621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9497416233272080004621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P02AtanMagnitude = N3.frac (9497416233272080004621) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9497416233272080004621 : Int) * 1180954454150000000000 = (9497416233272080004621 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082P02AtanArgument = q11EdgeS003G009082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P02AtanMagnitude = q11EdgeS003G009082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P02AtanMagnitude = N3.frac (9497416233272080004621) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (9497416233272080004621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8316461779122080004620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (9497416233272080004621 : Int) = (1180954454150000000000 : Int) * 1 * (9497416233272080004621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P02AtanMagnitude) = N3.frac (1180954454150000000000) (9497416233272080004621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P02AtanReduced = N3.frac (1180954454150000000000) (9497416233272080004621) := rfl
  have hInt14 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 9497416233272080004621 = (1180954454150000000000 : Int) * 9497416233272080004621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P02AtanMagnitude) = q11EdgeS003G009082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P02AtanIndex_exact : atIdx q11EdgeS003G009082P02AtanReduced = q11EdgeS003G009082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P02AtanReduced = N3.frac (1180954454150000000000) (9497416233272080004621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9497416233272080004621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9497416233272080004620 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1180954454150000000000 : Int) * 8 < (1 : Int) * 9497416233272080004621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49780600072080004620 rfl
  have hBridge13 : q11EdgeS003G009082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G009082P02AtanIndex]
theorem q11EdgeS003G009082P02AtanRatio_exact : (q11EdgeS003G009082P02AtanReduced - (q11EdgeS003G009082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P02AtanReduced * ((q11EdgeS003G009082P02AtanIndex : Rat) / 4)) = q11EdgeS003G009082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P02AtanReduced = N3.frac (1180954454150000000000) (9497416233272080004621) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G009082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G009082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G009082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 1 - (0 : Int) * 9497416233272080004621) * (9497416233272080004621 : Int) = (1180954454150000000000 : Int) * 9497416233272080004621 * 1 := rfl
  have hBridge16 : (q11EdgeS003G009082P02AtanReduced - ((q11EdgeS003G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1180954454150000000000) (9497416233272080004621) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9497416233272080004621 * 1 := rfl
  have hBridge22 : (q11EdgeS003G009082P02AtanReduced * ((q11EdgeS003G009082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P02AtanReduced * ((q11EdgeS003G009082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1180954454150000000000 : Int) * 1 * (9497416233272080004621 : Int) = (1180954454150000000000 : Int) * 9497416233272080004621 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P02AtanReduced - ((q11EdgeS003G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P02AtanReduced * ((q11EdgeS003G009082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1180954454150000000000) (9497416233272080004621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P02AtanRatio = N3.frac (1180954454150000000000) (9497416233272080004621) := rfl
  have hInt35 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9497416233272080004621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1180954454150000000000 : Int) * 9497416233272080004621 = (1180954454150000000000 : Int) * 9497416233272080004621 := rfl
  have hBridge38 : ((q11EdgeS003G009082P02AtanReduced - ((q11EdgeS003G009082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P02AtanReduced * ((q11EdgeS003G009082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P02AtanDown_exact : rdn q11EdgeS003G009082P02AtanRatio = q11EdgeS003G009082P02AtanDown := by
  have hBridge1 : q11EdgeS003G009082P02AtanRatio = N3.frac (1180954454150000000000) (9497416233272080004621) := rfl
  have hInt2 : 0 < (9497416233272080004621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136718568747 : Int) * 9497416233272080004621 ≤ (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4301399602939733820113 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 < ((136718568747 : Int)+1) * 9497416233272080004621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5196016630332346184507 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P02AtanRatio) = N3.frac (136718568747) 1099511627776 := root129_rdn_cert (136718568747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136718568747 : Int) * 1099511627776 = (136718568747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P02AtanRatio) = q11EdgeS003G009082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P02AtanUp_exact : rup q11EdgeS003G009082P02AtanRatio = q11EdgeS003G009082P02AtanUp := by
  have hBridge1 : q11EdgeS003G009082P02AtanRatio = N3.frac (1180954454150000000000) (9497416233272080004621) := rfl
  have hInt2 : 0 < (9497416233272080004621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136718568748 : Int)-1) * 9497416233272080004621 < (1180954454150000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4301399602939733820112 rfl
  have hInt4 : (1180954454150000000000 : Int) * 1099511627776 ≤ (136718568748 : Int) * 9497416233272080004621 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5196016630332346184508 rfl
  have hBridge5 : (rup q11EdgeS003G009082P02AtanRatio) = N3.frac (136718568748) 1099511627776 := root129_rup_cert (136718568748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P02AtanUp = N3.frac (34179642187) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136718568748 : Int) * 274877906944 = (34179642187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P02AtanRatio) = q11EdgeS003G009082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P02AtanH0 : Rat := ((989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G009082P02AtanH1 : Rat := ((814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G009082P02AtanH2 : Rat := ((134562555427505126695578333332175742785079368445653378424293589753555073957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G009082P02AtanH3 : Rat := ((15885632124593602366550029843390468645099735297751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G009082P02AtanH4 : Rat := ((13129956312398867435417855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G009082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P02AtanP1 : Rat := ((18691967040228165150009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G009082P02AtanP2 : Rat := ((349389631832976072527341826742398629472700081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G009082P02AtanP3 : Rat := ((6530779482419442070548483191503414364297581964951444862551631450729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G009082P02AtanP4 : Rat := ((122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G009082P02AtanP5 : Rat := ((2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G009082P02AtanP6 : Rat := ((42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G009082P02AtanH6_exact : hsum (-q11EdgeS003G009082P02AtanDown ^ 2) 6 0 = q11EdgeS003G009082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge8 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (-18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P02AtanH5_exact : hsum (-q11EdgeS003G009082P02AtanDown ^ 2) 5 1 = q11EdgeS003G009082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge8 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (-18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18691967040228165150009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH6)) = q11EdgeS003G009082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P02AtanDown ^ 2) 5 0 q11EdgeS003G009082P02AtanH6 q11EdgeS003G009082P02AtanH5 q11EdgeS003G009082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15e2b273b72b94f5 : q11EdgeS003G009082P02AtanH4 = N3.frac (13129956312398867435417855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanH4_exact : hsum (-q11EdgeS003G009082P02AtanDown ^ 2) 4 2 = q11EdgeS003G009082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge8 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (-18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P02AtanH4 = N3.frac (13129956312398867435417855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15e2b273b72b94f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18691967040228165150009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18691967040228165150009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH5) = N3.frac (-18691967040228165150009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18691967040228165150009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13129956312398867435417855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH5)) = N3.frac (13129956312398867435417855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13129956312398867435417855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13129956312398867435417855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH5)) = q11EdgeS003G009082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P02AtanDown ^ 2) 4 1 q11EdgeS003G009082P02AtanH5 q11EdgeS003G009082P02AtanH4 q11EdgeS003G009082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9c18839566024e2b : q11EdgeS003G009082P02AtanH3 = N3.frac (15885632124593602366550029843390468645099735297751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanH3_exact : hsum (-q11EdgeS003G009082P02AtanDown ^ 2) 3 3 = q11EdgeS003G009082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge8 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (-18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P02AtanH3 = N3.frac (15885632124593602366550029843390468645099735297751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c18839566024e2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P02AtanH4 = N3.frac (13129956312398867435417855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_15e2b273b72b94f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18691967040228165150009 : Int) * (13129956312398867435417855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-27269412292332819098643330926949224445074667855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH4) = N3.frac (-27269412292332819098643330926949224445074667855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-27269412292332819098643330926949224445074667855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15885632124593602366550029843390468645099735297751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH4)) = N3.frac (15885632124593602366550029843390468645099735297751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15885632124593602366550029843390468645099735297751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15885632124593602366550029843390468645099735297751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH4)) = q11EdgeS003G009082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P02AtanDown ^ 2) 3 2 q11EdgeS003G009082P02AtanH4 q11EdgeS003G009082P02AtanH3 q11EdgeS003G009082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_98360a23c578bdac : q11EdgeS003G009082P02AtanH2 = N3.frac (134562555427505126695578333332175742785079368445653378424293589753555073957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanH2_exact : hsum (-q11EdgeS003G009082P02AtanDown ^ 2) 2 4 = q11EdgeS003G009082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge8 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (-18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P02AtanH2 = N3.frac (134562555427505126695578333332175742785079368445653378424293589753555073957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_98360a23c578bdac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P02AtanH3 = N3.frac (15885632124593602366550029843390468645099735297751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c18839566024e2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-18691967040228165150009 : Int) * (15885632124593602366550029843390468645099735297751 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-296933712086093336467114845005796586727378322753856270214017549195329759 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH3) = N3.frac (-296933712086093336467114845005796586727378322753856270214017549195329759) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-296933712086093336467114845005796586727378322753856270214017549195329759 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134562555427505126695578333332175742785079368445653378424293589753555073957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH3)) = N3.frac (134562555427505126695578333332175742785079368445653378424293589753555073957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134562555427505126695578333332175742785079368445653378424293589753555073957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134562555427505126695578333332175742785079368445653378424293589753555073957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH3)) = q11EdgeS003G009082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P02AtanDown ^ 2) 2 3 q11EdgeS003G009082P02AtanH3 q11EdgeS003G009082P02AtanH2 q11EdgeS003G009082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0196028f935295d4 : q11EdgeS003G009082P02AtanH1 = N3.frac (814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanH1_exact : hsum (-q11EdgeS003G009082P02AtanDown ^ 2) 1 5 = q11EdgeS003G009082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge8 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (-18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P02AtanH1 = N3.frac (814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0196028f935295d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P02AtanH2 = N3.frac (134562555427505126695578333332175742785079368445653378424293589753555073957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_98360a23c578bdac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18691967040228165150009 : Int) * (134562555427505126695578333332175742785079368445653378424293589753555073957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2515238850899801423269485404740275536527967441949077614319916399208929756184983376070441994215613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH2) = N3.frac (-2515238850899801423269485404740275536527967441949077614319916399208929756184983376070441994215613) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2515238850899801423269485404740275536527967441949077614319916399208929756184983376070441994215613 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH2)) = N3.frac (814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH2)) = q11EdgeS003G009082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P02AtanDown ^ 2) 1 4 q11EdgeS003G009082P02AtanH2 q11EdgeS003G009082P02AtanH1 q11EdgeS003G009082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_004f98878f4fb691 : q11EdgeS003G009082P02AtanH0 = N3.frac (989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanH0_exact : hsum (-q11EdgeS003G009082P02AtanDown ^ 2) 0 6 = q11EdgeS003G009082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge8 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (-18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P02AtanH0 = N3.frac (989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_004f98878f4fb691
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P02AtanH1 = N3.frac (814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0196028f935295d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-18691967040228165150009 : Int) * (814809292276850977452274900661056737512457338781464083586651269813927805156991661630629077487934921 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-5076796145103512036643593481534761109500139916562743459851592068412093156220365111978564165713733398003691932045864854763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH1) = N3.frac (-5076796145103512036643593481534761109500139916562743459851592068412093156220365111978564165713733398003691932045864854763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-5076796145103512036643593481534761109500139916562743459851592068412093156220365111978564165713733398003691932045864854763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH1)) = N3.frac (989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P02AtanDown ^ 2)) * q11EdgeS003G009082P02AtanH1)) = q11EdgeS003G009082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P02AtanDown ^ 2) 0 5 q11EdgeS003G009082P02AtanH1 q11EdgeS003G009082P02AtanH0 q11EdgeS003G009082P02AtanH1_exact hBridge33
theorem q11EdgeS003G009082P02AtanP0_exact : (q11EdgeS003G009082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc5bc513a7281796 : q11EdgeS003G009082P02AtanP1 = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanP1_exact : (q11EdgeS003G009082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P02AtanP1 = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc5bc513a7281796
  have hBridge2 : q11EdgeS003G009082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge10 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18691967040228165150009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P02AtanP0 * (q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18691967040228165150009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18691967040228165150009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P02AtanP0 * (q11EdgeS003G009082P02AtanDown ^ 2)) = q11EdgeS003G009082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02AtanDown ^ 2) 0 q11EdgeS003G009082P02AtanP0 q11EdgeS003G009082P02AtanP1 q11EdgeS003G009082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dd559566e66b8c29 : q11EdgeS003G009082P02AtanP2 = N3.frac (349389631832976072527341826742398629472700081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanP2_exact : (q11EdgeS003G009082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P02AtanP2 = N3.frac (349389631832976072527341826742398629472700081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd559566e66b8c29
  have hBridge2 : q11EdgeS003G009082P02AtanP1 = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc5bc513a7281796
  have hBridge3 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge10 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18691967040228165150009 : Int) * (18691967040228165150009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (349389631832976072527341826742398629472700081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P02AtanP1 * (q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (349389631832976072527341826742398629472700081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (349389631832976072527341826742398629472700081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (349389631832976072527341826742398629472700081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P02AtanP1 * (q11EdgeS003G009082P02AtanDown ^ 2)) = q11EdgeS003G009082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02AtanDown ^ 2) 1 q11EdgeS003G009082P02AtanP1 q11EdgeS003G009082P02AtanP2 q11EdgeS003G009082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8cb437670d761ee9 : q11EdgeS003G009082P02AtanP3 = N3.frac (6530779482419442070548483191503414364297581964951444862551631450729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanP3_exact : (q11EdgeS003G009082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P02AtanP3 = N3.frac (6530779482419442070548483191503414364297581964951444862551631450729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8cb437670d761ee9
  have hBridge2 : q11EdgeS003G009082P02AtanP2 = N3.frac (349389631832976072527341826742398629472700081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd559566e66b8c29
  have hBridge3 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge10 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (349389631832976072527341826742398629472700081 : Int) * (18691967040228165150009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6530779482419442070548483191503414364297581964951444862551631450729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P02AtanP2 * (q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (6530779482419442070548483191503414364297581964951444862551631450729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6530779482419442070548483191503414364297581964951444862551631450729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6530779482419442070548483191503414364297581964951444862551631450729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P02AtanP2 * (q11EdgeS003G009082P02AtanDown ^ 2)) = q11EdgeS003G009082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02AtanDown ^ 2) 2 q11EdgeS003G009082P02AtanP2 q11EdgeS003G009082P02AtanP3 q11EdgeS003G009082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a512367d66a3a054 : q11EdgeS003G009082P02AtanP4 = N3.frac (122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanP4_exact : (q11EdgeS003G009082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P02AtanP4 = N3.frac (122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a512367d66a3a054
  have hBridge2 : q11EdgeS003G009082P02AtanP3 = N3.frac (6530779482419442070548483191503414364297581964951444862551631450729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8cb437670d761ee9
  have hBridge3 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge10 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6530779482419442070548483191503414364297581964951444862551631450729 : Int) * (18691967040228165150009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P02AtanP3 * (q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P02AtanP3 * (q11EdgeS003G009082P02AtanDown ^ 2)) = q11EdgeS003G009082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02AtanDown ^ 2) 3 q11EdgeS003G009082P02AtanP3 q11EdgeS003G009082P02AtanP4 q11EdgeS003G009082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0a7455bcfd2d09a1 : q11EdgeS003G009082P02AtanP5 = N3.frac (2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanP5_exact : (q11EdgeS003G009082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P02AtanP5 = N3.frac (2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a7455bcfd2d09a1
  have hBridge2 : q11EdgeS003G009082P02AtanP4 = N3.frac (122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a512367d66a3a054
  have hBridge3 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge10 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122073114832382566918163533915860609573209746453236485734141544772719237348623264577406561 : Int) * (18691967040228165150009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P02AtanP4 * (q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P02AtanP4 * (q11EdgeS003G009082P02AtanDown ^ 2)) = q11EdgeS003G009082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02AtanDown ^ 2) 4 q11EdgeS003G009082P02AtanP4 q11EdgeS003G009082P02AtanP5 q11EdgeS003G009082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_751580f53c2d4cb0 : q11EdgeS003G009082P02AtanP6 = N3.frac (42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanP6_exact : (q11EdgeS003G009082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P02AtanP6 = N3.frac (42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_751580f53c2d4cb0
  have hBridge2 : q11EdgeS003G009082P02AtanP5 = N3.frac (2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a7455bcfd2d09a1
  have hBridge3 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136718568747 : Int) * (136718568747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18691967040228165150009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P02AtanDown ^ 2) = (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanDown) := pow_two q11EdgeS003G009082P02AtanDown
  have hBridge10 : (q11EdgeS003G009082P02AtanDown ^ 2) = N3.frac (18691967040228165150009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2281786638944882896062703604556947910919450942878258875935127516057434669750309525458571669483680703982745809049 : Int) * (18691967040228165150009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P02AtanP5 * (q11EdgeS003G009082P02AtanDown ^ 2)) = N3.frac (42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P02AtanP5 * (q11EdgeS003G009082P02AtanDown ^ 2)) = q11EdgeS003G009082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P02AtanDown ^ 2) 5 q11EdgeS003G009082P02AtanP5 q11EdgeS003G009082P02AtanP6 q11EdgeS003G009082P02AtanP5_exact hBridge19
def q11EdgeS003G009082P02AtanSeries : QI := ⟨((2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Rat) / (5005 * 2 ^ 520)), ((2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G009082P02AtanShifted : QI := ⟨((2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Rat) / (5005 * 2 ^ 520)), ((2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G009082P02AtanPositive : QI := ⟨((474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G009082P02AtanValue : QI := ⟨((1591088422687 : Rat) / 1099511627776), ((795544211345 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9ec5b457d1ae0f64 : q11EdgeS003G009082P02AtanSeries.lo = N3.frac (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60ce65f95f5c06f6 : q11EdgeS003G009082P02AtanSeries.hi = N3.frac (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanSeries_exact : atser q11EdgeS003G009082P02AtanRatio = q11EdgeS003G009082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P02AtanRatio q11EdgeS003G009082P02AtanDown q11EdgeS003G009082P02AtanUp q11EdgeS003G009082P02AtanH0 q11EdgeS003G009082P02AtanP6 q11EdgeS003G009082P02AtanSeries
    q11EdgeS003G009082P02AtanDown_exact q11EdgeS003G009082P02AtanUp_exact q11EdgeS003G009082P02AtanH0_exact q11EdgeS003G009082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P02AtanDown = N3.frac (136718568747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P02AtanUp = N3.frac (34179642187) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G009082P02AtanH0 = N3.frac (989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_004f98878f4fb691
  have hBridge7 : q11EdgeS003G009082P02AtanP6 = N3.frac (42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_751580f53c2d4cb0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (136718568747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136718568747 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G009082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (136718568747 : Int) * (989089406918356294980885287739624810507436590322688308979952260199737241320263494820434896847139331704819029277461920094997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (135226888076696752531584376262750770891347817428775736485128780530895807978780573660762106865033472271972937165464483260182468115258759 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanH0) = N3.frac (135226888076696752531584376262750770891347817428775736485128780530895807978780573660762106865033472271972937165464483260182468115258759) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (136718568747 : Int) * (42651080647990755660627192677130749277307074155255473335064587134995113683779858817352959278917170146212102966843723666229381154631441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5831194701706165435207938243165915319777127784924722382508053121901001219684937046534224679738528674353595441115866295666852529660744903806174427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanP6) = N3.frac (5831194701706165435207938243165915319777127784924722382508053121901001219684937046534224679738528674353595441115866295666852529660744903806174427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5831194701706165435207938243165915319777127784924722382508053121901001219684937046534224679738528674353595441115866295666852529660744903806174427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5831194701706165435207938243165915319777127784924722382508053121901001219684937046534224679738528674353595441115866295666852529660744903806174427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanP6) / (13 : Rat)) = N3.frac (5831194701706165435207938243165915319777127784924722382508053121901001219684937046534224679738528674353595441115866295666852529660744903806174427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((135226888076696752531584376262750770891347817428775736485128780530895807978780573660762106865033472271972937165464483260182468115258759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5831194701706165435207938243165915319777127784924722382508053121901001219684937046534224679738528674353595441115866295666852529660744903806174427 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanH0) - ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanP6) / (13 : Rat))) = N3.frac (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((135226888076696752531584376262750770891347817428775736485128780530895807978780573660762106865033472271972937165464483260182468115258759 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5831194701706165435207938243165915319777127784924722382508053121901001219684937046534224679738528674353595441115866295666852529660744903806174427 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2125230594528977520772313659854660569951281083027377887419114142206297205432217358270428348391193508975640816642511681935741321275603016467072211562513837296987 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanH0) + ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanP6) / (13 : Rat))) = N3.frac (2125230594528977520772313659854660569951281083027377887419114142206297205432217358270428348391193508975640816642511681935741321275603016467072211562513837296987) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34179642187 : Int) * 1099511627776 - (136718568747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G009082P02AtanUp - q11EdgeS003G009082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2125230594528977520772313659854660569951281083027377887419114142206297205432217358270428348391193508975640816642511681935741321275603016467072211562513837296987 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanH0) + ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P02AtanUp - q11EdgeS003G009082P02AtanDown)) = N3.frac (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G009082P02AtanSeries.lo = N3.frac (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ec5b457d1ae0f64
  have hBridge52 : q11EdgeS003G009082P02AtanSeries.hi = N3.frac (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60ce65f95f5c06f6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanH0) - ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanP6) / (13 : Rat))) = q11EdgeS003G009082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanH0) + ((q11EdgeS003G009082P02AtanDown * q11EdgeS003G009082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P02AtanUp - q11EdgeS003G009082P02AtanDown)) = q11EdgeS003G009082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6da9efb5be29f08c : q11EdgeS003G009082P02AtanShifted.lo = N3.frac (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5d0f131bd496bff : q11EdgeS003G009082P02AtanShifted.hi = N3.frac (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanShifted_exact : atanS q11EdgeS003G009082P02AtanReduced = q11EdgeS003G009082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P02AtanReduced q11EdgeS003G009082P02AtanRatio q11EdgeS003G009082P02AtanIndex q11EdgeS003G009082P02AtanSeries q11EdgeS003G009082P02AtanShifted
    q11EdgeS003G009082P02AtanIndex_exact q11EdgeS003G009082P02AtanRatio_exact q11EdgeS003G009082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P02AtanSeries.lo = N3.frac (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ec5b457d1ae0f64
  have hBridge5 : q11EdgeS003G009082P02AtanSeries.hi = N3.frac (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60ce65f95f5c06f6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G009082P02AtanSeries.lo) = N3.frac (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G009082P02AtanSeries.hi) = N3.frac (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G009082P02AtanShifted.lo = N3.frac (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6da9efb5be29f08c
  have hBridge17 : q11EdgeS003G009082P02AtanShifted.hi = N3.frac (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d0f131bd496bff
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G009082P02AtanSeries.lo) = q11EdgeS003G009082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G009082P02AtanSeries.hi) = q11EdgeS003G009082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G009082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aa9600b0aa9ba150 : q11EdgeS003G009082P02AtanPositive.lo = N3.frac (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e906948f7aa4dd1 : q11EdgeS003G009082P02AtanPositive.hi = N3.frac (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P02AtanPositive_exact : atanP q11EdgeS003G009082P02AtanMagnitude = q11EdgeS003G009082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P02AtanMagnitude q11EdgeS003G009082P02AtanReduced q11EdgeS003G009082P02AtanShifted q11EdgeS003G009082P02AtanPositive
    q11EdgeS003G009082P02AtanReduced_exact q11EdgeS003G009082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P02AtanMagnitude = N3.frac (9497416233272080004621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (9497416233272080004621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8316461779122080004620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P02AtanShifted.lo = N3.frac (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6da9efb5be29f08c
  have hBridge24 : q11EdgeS003G009082P02AtanShifted.hi = N3.frac (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d0f131bd496bff
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2125230594544601872266645200972725464086395880387649621123152322816347286015142343823221275319895641021473593958166615726003961423194733585347049430471819627867 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P02AtanShifted.hi) = N3.frac (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2125230594524487500851999912469550457504043328231149499024722105971766004528353587331270946865362155972242149563259413446082104227939540019233437986583082988197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P02AtanShifted.lo) = N3.frac (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P02AtanPositive.lo = N3.frac (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa9600b0aa9ba150
  have hBridge46 : q11EdgeS003G009082P02AtanPositive.hi = N3.frac (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e906948f7aa4dd1
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P02AtanShifted.hi) = q11EdgeS003G009082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P02AtanShifted.lo) = q11EdgeS003G009082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P02AtanValue_exact : atanI q11EdgeS003G009082P02AtanArgument = q11EdgeS003G009082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P02AtanArgument q11EdgeS003G009082P02AtanMagnitude q11EdgeS003G009082P02AtanPositive q11EdgeS003G009082P02AtanValue
    q11EdgeS003G009082P02AtanMagnitude_exact q11EdgeS003G009082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P02AtanArgument = N3.frac (9497416233272080004621) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (9497416233272080004621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9497416233272080004621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P02AtanPositive.lo = N3.frac (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa9600b0aa9ba150
  have hBridge10 : q11EdgeS003G009082P02AtanPositive.hi = N3.frac (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e906948f7aa4dd1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1591088422687 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259428950711816509326806622286584917128229677609296369230753595729753869513237545881883717314943004352039138000388729349244625199917504625343879312882169848901416527748661248 rfl
  have hInt13 : (474161620609962724978200167996239876952605367235662654523910991889918722526820492440219930912175729593767958851606047994208800942082485229636020667157141494859452633180718673 : Int) * 1099511627776 < ((1591088422687 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 68237449138587291861513666365857758008656191199614416196523870216669123506870377061931618926880001778764619080780033758778022180325623219294306298814367751098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P02AtanPositive.lo) = N3.frac (1591088422687) 1099511627776 := root129_rdn_cert (1591088422687 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1591088422690 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25925095222035951035366590700977379933010516872572785704759320056270557292867619485934860486699103563113813798306362358299293822386763332428943898540302527319828135344603135 rfl
  have hInt17 : (474161620610346376168014565221153650692249676964380573963789723160472776604385437289711230303670416796248560580020271710927003099895387638279802335223837492963068060750920111 : Int) * 1099511627776 ≤ (1591088422690 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 301741304628367850152953697951465295203875351936337999722518145890152435727240303457880475755123902567689943282862400749723353557856364512209241713156235072680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G009082P02AtanPositive.hi) = N3.frac (1591088422690) 1099511627776 := root129_rup_cert (1591088422690 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P02AtanValue.lo = N3.frac (1591088422687) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G009082P02AtanValue.hi = N3.frac (795544211345) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1591088422687 : Int) * 1099511627776 = (1591088422687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P02AtanPositive.lo) = q11EdgeS003G009082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1591088422690 : Int) * 549755813888 = (795544211345 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P02AtanPositive.hi) = q11EdgeS003G009082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P02 : EV := ⟨⟨((-187423560609 : Rat) / 549755813888), ((-374847121215 : Rat) / 1099511627776)⟩, ⟨((10972298525 : Rat) / 17179869184), ((702227105601 : Rat) / 1099511627776)⟩, ⟨((1591088422687 : Rat) / 1099511627776), ((795544211345 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G009082P02AtU_exact : edge q11EdgeS003G009082P02U q11EdgeS003G009082Y = q11EdgeS003G009082P02 := by
  refine q11Edge082_exact q11EdgeS003G009082P02U q11EdgeS003G009082Y q11EdgeS003G009082P02LogArgument q11EdgeS003G009082P02AtanArgument q11EdgeS003G009082P02LogValue q11EdgeS003G009082P02AtanValue q11EdgeS003G009082P02
    q11EdgeS003G009082P02LogArgument_exact q11EdgeS003G009082P02AtanArgument_exact q11EdgeS003G009082P02LogValue_exact q11EdgeS003G009082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P02U = N3.frac (9497416233272080004621) (5053189428987880645000) := rfl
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
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (9497416233272080004621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9497416233272080004621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P02LogValue.lo = N3.frac (10972298525) (8589934592) := rfl
  have hBridge25 : q11EdgeS003G009082P02LogValue.hi = N3.frac (702227105601) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (10972298525 : Int) * (17179869184 : Int) = (10972298525 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.lo) = N3.frac (10972298525) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (702227105601 : Int) * (1099511627776 : Int) = (702227105601 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.hi) = N3.frac (702227105601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P02AtanValue.lo = N3.frac (1591088422687) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G009082P02AtanValue.hi = N3.frac (795544211345) (549755813888) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((10972298525 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-6207570659 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.lo) - (1 : Rat)) = N3.frac (-6207570659) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86813133351983447002505543680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9497416233272080004621 : Int) * (-6207570659 : Int) * (86813133351983447002505543680000 : Int) = (-58955882345970063400585904015239 : Int) * 5053189428987880645000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS003G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.lo) - (1 : Rat))) = N3.frac (-58955882345970063400585904015239) (86813133351983447002505543680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (1591088422687 : Int) * (8681313335198344700250554368 : Int) = (2935942124560485252032890625 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P02AtanValue.lo) = N3.frac (2935942124560485252032890625) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86813133351983447002505543680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86813133351983447002505543680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-58955882345970063400585904015239 : Int) * 8681313335198344700250554368 + (2935942124560485252032890625 : Int) * 86813133351983447002505543680000) * (86813133351983447002505543680000 : Int) = (-29596461100365210880256997765239 : Int) * 86813133351983447002505543680000 * 8681313335198344700250554368 := rfl
  have hBridge57 : ((q11EdgeS003G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P02AtanValue.lo)) = N3.frac (-29596461100365210880256997765239) (86813133351983447002505543680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((702227105601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-397284522175 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.hi) - (1 : Rat)) = N3.frac (-397284522175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (222241621381077624326414191820800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9497416233272080004621 : Int) * (-397284522175 : Int) * (222241621381077624326414191820800 : Int) = (-150927058805303465656169031078827 : Int) * 5053189428987880645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.hi) - (1 : Rat))) = N3.frac (-150927058805303465656169031078827) (222241621381077624326414191820800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (795544211345 : Int) * (4340656667599172350125277184 : Int) = (1467971062283010488018359375 : Int) * 1010637885797576129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P02AtanValue.hi) = N3.frac (1467971062283010488018359375) (4340656667599172350125277184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (222241621381077624326414191820800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4340656667599172350125277184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (222241621381077624326414191820800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-150927058805303465656169031078827 : Int) * 4340656667599172350125277184 + (1467971062283010488018359375 : Int) * 222241621381077624326414191820800) * (222241621381077624326414191820800 : Int) = (-75766940416413328669629031078827 : Int) * 222241621381077624326414191820800 * 4340656667599172350125277184 := rfl
  have hBridge77 : ((q11EdgeS003G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P02AtanValue.hi)) = N3.frac (-75766940416413328669629031078827) (222241621381077624326414191820800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86813133351983447002505543680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-374847121218 : Int) * 86813133351983447002505543680000 ≤ (-29596461100365210880256997765239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33720696244796847461226602561536 rfl
  have hInt80 : (-29596461100365210880256997765239 : Int) * 1099511627776 < ((-374847121218 : Int)+1) * 86813133351983447002505543680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53092437107186599541278941118463 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P02AtanValue.lo))) = N3.frac (-374847121218) 1099511627776 := root129_rdn_cert (-374847121218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (222241621381077624326414191820800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-374847121215 : Int)-1) * 222241621381077624326414191820800 < (-75766940416413328669629031078827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215359301422386416527325211394047 rfl
  have hInt84 : (-75766940416413328669629031078827 : Int) * 1099511627776 ≤ (-374847121215 : Int) * 222241621381077624326414191820800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6882319958691207799088980426752 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P02AtanValue.hi))) = N3.frac (-374847121215) 1099511627776 := root129_rup_cert (-374847121215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P02.g.lo = N3.frac (-187423560609) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-374847121218 : Int) * 549755813888 = (-187423560609 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P02AtanValue.lo))) = q11EdgeS003G009082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P02.g.hi = N3.frac (-374847121215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-374847121215 : Int) * 1099511627776 = (-374847121215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P02AtanValue.hi))) = q11EdgeS003G009082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P02.l.lo = N3.frac (10972298525) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (10972298525 : Int) * 17179869184 = (10972298525 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.lo) = q11EdgeS003G009082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P02.l.hi = N3.frac (702227105601) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (702227105601 : Int) * 1099511627776 = (702227105601 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P02LogValue.hi) = q11EdgeS003G009082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P02.a.lo = N3.frac (1591088422687) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1591088422687 : Int) * 1099511627776 = (1591088422687 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G009082P02AtanValue.lo = q11EdgeS003G009082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P02.a.hi = N3.frac (795544211345) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (795544211345 : Int) * 549755813888 = (795544211345 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G009082P02AtanValue.hi = q11EdgeS003G009082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P02_exact : edge (q11EdgeS003G009082X - pinnedEdge 2) q11EdgeS003G009082Y = q11EdgeS003G009082P02 := by
  rw [q11EdgeS003G009082P02U_exact]
  exact q11EdgeS003G009082P02AtU_exact

end Li2Lean.P0.Q11Data
end
