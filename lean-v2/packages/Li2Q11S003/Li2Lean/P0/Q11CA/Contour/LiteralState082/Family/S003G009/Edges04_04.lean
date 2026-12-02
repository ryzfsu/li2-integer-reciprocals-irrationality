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
def q11EdgeS003G009082P04U : Rat := ((8234118876025109843371 : Rat) / 5053189428987880645000)
def q11EdgeS003G009082P04LogArgument : Rat := ((69195367087289742698772239646226116152643641 : Rat) / 25534723405234863247855550288765616025000000)
def q11EdgeS003G009082P04AtanArgument : Rat := ((8234118876025109843371 : Rat) / 1180954454150000000000)
theorem q11EdgeS003G009082P04U_exact : q11EdgeS003G009082X - pinnedEdge 4 = q11EdgeS003G009082P04U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (24 : Int) * 5053189428987880645000) * (5053189428987880645000 : Int) = (8234118876025109843371 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 4) = N3.frac (8234118876025109843371) (5053189428987880645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P04U = N3.frac (8234118876025109843371) (5053189428987880645000) := rfl
  have hInt9 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8234118876025109843371 : Int) * 5053189428987880645000 = (8234118876025109843371 : Int) * 5053189428987880645000 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 4) = q11EdgeS003G009082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P04LogArgument_exact : q11EdgeS003G009082P04U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P04LogArgument := by
  have hBridge1 : q11EdgeS003G009082P04U = N3.frac (8234118876025109843371) (5053189428987880645000) := rfl
  have hInt2 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8234118876025109843371 : Int) * (8234118876025109843371 : Int) * (25534723405234863247855550288765616025000000 : Int) = (67800713664513018246549739646226116152643641 : Int) * 5053189428987880645000 * 5053189428987880645000 := rfl
  have hBridge6 : (q11EdgeS003G009082P04U * q11EdgeS003G009082P04U) = N3.frac (67800713664513018246549739646226116152643641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04U ^ 2) = (q11EdgeS003G009082P04U * q11EdgeS003G009082P04U) := pow_two q11EdgeS003G009082P04U
  have hBridge8 : (q11EdgeS003G009082P04U ^ 2) = N3.frac (67800713664513018246549739646226116152643641) (25534723405234863247855550288765616025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67800713664513018246549739646226116152643641 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 25534723405234863247855550288765616025000000) * (25534723405234863247855550288765616025000000 : Int) = (69195367087289742698772239646226116152643641 : Int) * 25534723405234863247855550288765616025000000 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P04U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (69195367087289742698772239646226116152643641) (25534723405234863247855550288765616025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P04LogArgument = N3.frac (69195367087289742698772239646226116152643641) (25534723405234863247855550288765616025000000) := rfl
  have hInt23 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69195367087289742698772239646226116152643641 : Int) * 25534723405234863247855550288765616025000000 = (69195367087289742698772239646226116152643641 : Int) * 25534723405234863247855550288765616025000000 := rfl
  have hBridge26 : ((q11EdgeS003G009082P04U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P04AtanArgument_exact : q11EdgeS003G009082P04U / q11EdgeS003G009082Y = q11EdgeS003G009082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P04U = N3.frac (8234118876025109843371) (5053189428987880645000) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8234118876025109843371 : Int) * 1010637885797576129 * (1180954454150000000000 : Int) = (8234118876025109843371 : Int) * 5053189428987880645000 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P04U / q11EdgeS003G009082Y) = N3.frac (8234118876025109843371) (1180954454150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P04AtanArgument = N3.frac (8234118876025109843371) (1180954454150000000000) := rfl
  have hInt10 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8234118876025109843371 : Int) * 1180954454150000000000 = (8234118876025109843371 : Int) * 1180954454150000000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P04U / q11EdgeS003G009082Y) = q11EdgeS003G009082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P04LogK : Int := 2
def q11EdgeS003G009082P04LogDown : Rat := ((744878938899 : Rat) / 1099511627776)
def q11EdgeS003G009082P04LogUp : Rat := ((186219734725 : Rat) / 274877906944)
def q11EdgeS003G009082P04LogY : Rat := ((-354632688877 : Rat) / 1844390566675)
theorem q11EdgeS003G009082P04LogK_exact : logRed q11EdgeS003G009082P04LogArgument = q11EdgeS003G009082P04LogK := by
  have hBridge1 : q11EdgeS003G009082P04LogArgument = N3.frac (69195367087289742698772239646226116152643641) (25534723405234863247855550288765616025000000) := rfl
  have hInt2 : (25534723405234863247855550288765616025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2659622094204259996226598592746861626978039 : Int) * 69195367087289742698772239646226116152643641 + (7207187021426730364445202461541360781836308 : Int) * 25534723405234863247855550288765616025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P04LogArgument.num = (69195367087289742698772239646226116152643641 : Int) ∧ q11EdgeS003G009082P04LogArgument.den = (25534723405234863247855550288765616025000000 : Nat) := N3.canonical hInt2 (-2659622094204259996226598592746861626978039) (7207187021426730364445202461541360781836308) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69195367087289742698772239646226116152643641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69195367087289742698772239646226116152643641 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69195367087289742698772239646226116152643641 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25534723405234863247855550288765616025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25534723405234863247855550288765616025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25534723405234863247855550288765616025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51069446810469726495711100577531232050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69195367087289742698772239646226116152643641 : Int) * 1 * (51069446810469726495711100577531232050000000 : Int) = (69195367087289742698772239646226116152643641 : Int) * 25534723405234863247855550288765616025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P04LogArgument / pow2z (1 : Int)) = N3.frac (69195367087289742698772239646226116152643641) (51069446810469726495711100577531232050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51069446810469726495711100577531232050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51069446810469726495711100577531232049999999 rfl
  have hInt41 : (4 : Int) * 51069446810469726495711100577531232050000000 < (69195367087289742698772239646226116152643641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3308314019990322113472316628553420257930922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G009082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69195367087289742698772239646226116152643641 : Int) - (Nat.log2 25534723405234863247855550288765616025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G009082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G009082P04LogDown_exact : rdn (q11EdgeS003G009082P04LogArgument / pow2z q11EdgeS003G009082P04LogK) = q11EdgeS003G009082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogArgument = N3.frac (69195367087289742698772239646226116152643641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102138893620939452991422201155062464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69195367087289742698772239646226116152643641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (69195367087289742698772239646226116152643641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P04LogArgument / pow2z q11EdgeS003G009082P04LogK) = N3.frac (69195367087289742698772239646226116152643641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102138893620939452991422201155062464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (744878938899 : Int) * 102138893620939452991422201155062464100000000 ≤ (69195367087289742698772239646226116152643641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20581203099215904809378925483375175665372416 rfl
  have hInt18 : (69195367087289742698772239646226116152643641 : Int) * 1099511627776 < ((744878938899 : Int)+1) * 102138893620939452991422201155062464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81557690521723548182043275671687288434627583 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P04LogArgument / pow2z q11EdgeS003G009082P04LogK)) = N3.frac (744878938899) 1099511627776 := root129_rdn_cert (744878938899 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P04LogDown = N3.frac (744878938899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (744878938899 : Int) * 1099511627776 = (744878938899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P04LogArgument / pow2z q11EdgeS003G009082P04LogK)) = q11EdgeS003G009082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P04LogUp_exact : rup (q11EdgeS003G009082P04LogArgument / pow2z q11EdgeS003G009082P04LogK) = q11EdgeS003G009082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogArgument = N3.frac (69195367087289742698772239646226116152643641) (25534723405234863247855550288765616025000000) := rfl
  have hInt10 : (25534723405234863247855550288765616025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102138893620939452991422201155062464100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69195367087289742698772239646226116152643641 : Int) * 1 * (102138893620939452991422201155062464100000000 : Int) = (69195367087289742698772239646226116152643641 : Int) * 25534723405234863247855550288765616025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P04LogArgument / pow2z q11EdgeS003G009082P04LogK) = N3.frac (69195367087289742698772239646226116152643641) (102138893620939452991422201155062464100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102138893620939452991422201155062464100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((744878938900 : Int)-1) * 102138893620939452991422201155062464100000000 < (69195367087289742698772239646226116152643641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20581203099215904809378925483375175665372415 rfl
  have hInt18 : (69195367087289742698772239646226116152643641 : Int) * 1099511627776 ≤ (744878938900 : Int) * 102138893620939452991422201155062464100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81557690521723548182043275671687288434627584 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P04LogArgument / pow2z q11EdgeS003G009082P04LogK)) = N3.frac (744878938900) 1099511627776 := root129_rup_cert (744878938900 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P04LogUp = N3.frac (186219734725) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (744878938900 : Int) * 274877906944 = (186219734725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P04LogArgument / pow2z q11EdgeS003G009082P04LogK)) = q11EdgeS003G009082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P04LogY_exact : logCoordinate q11EdgeS003G009082P04LogDown = q11EdgeS003G009082P04LogY := by
  have hBridge1 : q11EdgeS003G009082P04LogDown = N3.frac (744878938899) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744878938899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-354632688877 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P04LogDown - (1 : Rat)) = N3.frac (-354632688877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((744878938899 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1844390566675 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P04LogDown + (1 : Rat)) = N3.frac (1844390566675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-354632688877 : Int) * 1099511627776 * (1844390566675 : Int) = (-354632688877 : Int) * 1099511627776 * (1844390566675 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P04LogDown - (1 : Rat)) / (q11EdgeS003G009082P04LogDown + (1 : Rat))) = N3.frac (-354632688877) (1844390566675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P04LogDown = ((q11EdgeS003G009082P04LogDown - (1 : Rat)) / (q11EdgeS003G009082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P04LogDown = N3.frac (-354632688877) (1844390566675) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt23 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-354632688877 : Int) * 1844390566675 = (-354632688877 : Int) * 1844390566675 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P04LogDown = q11EdgeS003G009082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P04LogH0 : Rat := ((319669997624202904846639120879042827977773015224309064073584748108393888500001411700094475878599359916577714447413752982002012 : Rat) / 315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125)
def q11EdgeS003G009082P04LogH1 : Rat := ((31638768461690876475116123332887852258205657030769976567293815174861431922859375607214084363514574503 : Rat) / 92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125)
def q11EdgeS003G009082P04LogH2 : Rat := ((5604426655879600297538350601190455423079162553780577755237094882521735416032 : Rat) / 27280390865106966882312709307381016640180117773192394010349807499686767578125)
def q11EdgeS003G009082P04LogH3 : Rat := ((1179575053756578270447584472695031345005566375452383 : Rat) / 8019454060069625299018432939107794120597367364453125)
def q11EdgeS003G009082P04LogH4 : Rat := ((38551421283018183541802036 : Rat) / 336775879681533034435006875)
def q11EdgeS003G009082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P04LogP1 : Rat := ((125764344020131079521129 : Rat) / 3401776562439727620555625)
def q11EdgeS003G009082P04LogP2 : Rat := ((15816670226813880020378506011438019407957434641 : Rat) / 11572083780764250070733669464802011718033719140625)
def q11EdgeS003G009082P04LogP3 : Rat := ((1989173155657985476953073115844610803059099279088048465444757596029689 : Rat) / 39365643383992737203914443444994252006031915978632603189537961760009765625)
def q11EdgeS003G009082P04LogP4 : Rat := ((250167057063780634848376379250518791388962865653003685940416507129263635659300836865786798881 : Rat) / 133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625)
def q11EdgeS003G009082P04LogP5 : Rat := ((31462095827073070620927379080930463829031452362089478606144338109725036190113560652127324224335951324461131313056649 : Rat) / 455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625)
def q11EdgeS003G009082P04LogP6 : Rat := ((3956809843190348119702793361461773034228291455600520091949068688576198649256869387522938628725876185037966437441279740980878032536169436721 : Rat) / 1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625)
theorem q11EdgeS003G009082P04LogH6_exact : hsum (q11EdgeS003G009082P04LogY ^ 2) 6 0 = q11EdgeS003G009082P04LogH6 := by
  have hBridge1 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt2 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge6 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge8 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P04LogH5_exact : hsum (q11EdgeS003G009082P04LogY ^ 2) 5 1 = q11EdgeS003G009082P04LogH5 := by
  have hBridge1 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt2 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge6 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge8 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125764344020131079521129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3401776562439727620555625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH6)) = q11EdgeS003G009082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 5 0 q11EdgeS003G009082P04LogH6 q11EdgeS003G009082P04LogH5 q11EdgeS003G009082P04LogH6_exact hBridge32
theorem q11EdgeS003G009082P04LogH4_exact : hsum (q11EdgeS003G009082P04LogY ^ 2) 4 2 = q11EdgeS003G009082P04LogH4 := by
  have hBridge1 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt2 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge6 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge8 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogH4 = N3.frac (38551421283018183541802036) (336775879681533034435006875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37419542186837003826111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125764344020131079521129 : Int) * (1 : Int) * (37419542186837003826111875 : Int) = (125764344020131079521129 : Int) * 3401776562439727620555625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH5) = N3.frac (125764344020131079521129) (37419542186837003826111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37419542186837003826111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336775879681533034435006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37419542186837003826111875 + (125764344020131079521129 : Int) * 9) * (336775879681533034435006875 : Int) = (38551421283018183541802036 : Int) * 9 * 37419542186837003826111875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH5)) = N3.frac (38551421283018183541802036) (336775879681533034435006875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336775879681533034435006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336775879681533034435006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38551421283018183541802036 : Int) * 336775879681533034435006875 = (38551421283018183541802036 : Int) * 336775879681533034435006875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH5)) = q11EdgeS003G009082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 4 1 q11EdgeS003G009082P04LogH5 q11EdgeS003G009082P04LogH4 q11EdgeS003G009082P04LogH5_exact hBridge32
theorem q11EdgeS003G009082P04LogH3_exact : hsum (q11EdgeS003G009082P04LogY ^ 2) 3 3 = q11EdgeS003G009082P04LogH3 := by
  have hBridge1 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt2 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge6 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge8 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogH3 = N3.frac (1179575053756578270447584472695031345005566375452383) (8019454060069625299018432939107794120597367364453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P04LogH4 = N3.frac (38551421283018183541802036) (336775879681533034435006875) := rfl
  have hInt19 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336775879681533034435006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1145636294295660757002633277015399160085338194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125764344020131079521129 : Int) * (38551421283018183541802036 : Int) * (1145636294295660757002633277015399160085338194921875 : Int) = (4848394208702501920707313668518883560032597218644 : Int) * 3401776562439727620555625 * 336775879681533034435006875 := rfl
  have hBridge23 : ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH4) = N3.frac (4848394208702501920707313668518883560032597218644) (1145636294295660757002633277015399160085338194921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1145636294295660757002633277015399160085338194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8019454060069625299018432939107794120597367364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1145636294295660757002633277015399160085338194921875 + (4848394208702501920707313668518883560032597218644 : Int) * 7) * (8019454060069625299018432939107794120597367364453125 : Int) = (1179575053756578270447584472695031345005566375452383 : Int) * 7 * 1145636294295660757002633277015399160085338194921875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH4)) = N3.frac (1179575053756578270447584472695031345005566375452383) (8019454060069625299018432939107794120597367364453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8019454060069625299018432939107794120597367364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8019454060069625299018432939107794120597367364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1179575053756578270447584472695031345005566375452383 : Int) * 8019454060069625299018432939107794120597367364453125 = (1179575053756578270447584472695031345005566375452383 : Int) * 8019454060069625299018432939107794120597367364453125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH4)) = q11EdgeS003G009082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 3 2 q11EdgeS003G009082P04LogH4 q11EdgeS003G009082P04LogH3 q11EdgeS003G009082P04LogH4_exact hBridge32
theorem q11EdgeS003G009082P04LogH2_exact : hsum (q11EdgeS003G009082P04LogY ^ 2) 2 4 = q11EdgeS003G009082P04LogH2 := by
  have hBridge1 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt2 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge6 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge8 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogH2 = N3.frac (5604426655879600297538350601190455423079162553780577755237094882521735416032) (27280390865106966882312709307381016640180117773192394010349807499686767578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P04LogH3 = N3.frac (1179575053756578270447584472695031345005566375452383) (8019454060069625299018432939107794120597367364453125) := rfl
  have hInt19 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8019454060069625299018432939107794120597367364453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27280390865106966882312709307381016640180117773192394010349807499686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125764344020131079521129 : Int) * (1179575053756578270447584472695031345005566375452383 : Int) * (27280390865106966882312709307381016640180117773192394010349807499686767578125 : Int) = (148348482858206921075808739714252095043138999142098953167133382584381900407 : Int) * 3401776562439727620555625 * 8019454060069625299018432939107794120597367364453125 := rfl
  have hBridge23 : ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH3) = N3.frac (148348482858206921075808739714252095043138999142098953167133382584381900407) (27280390865106966882312709307381016640180117773192394010349807499686767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27280390865106966882312709307381016640180117773192394010349807499686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27280390865106966882312709307381016640180117773192394010349807499686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27280390865106966882312709307381016640180117773192394010349807499686767578125 + (148348482858206921075808739714252095043138999142098953167133382584381900407 : Int) * 5) * (27280390865106966882312709307381016640180117773192394010349807499686767578125 : Int) = (5604426655879600297538350601190455423079162553780577755237094882521735416032 : Int) * 5 * 27280390865106966882312709307381016640180117773192394010349807499686767578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH3)) = N3.frac (5604426655879600297538350601190455423079162553780577755237094882521735416032) (27280390865106966882312709307381016640180117773192394010349807499686767578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27280390865106966882312709307381016640180117773192394010349807499686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27280390865106966882312709307381016640180117773192394010349807499686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5604426655879600297538350601190455423079162553780577755237094882521735416032 : Int) * 27280390865106966882312709307381016640180117773192394010349807499686767578125 = (5604426655879600297538350601190455423079162553780577755237094882521735416032 : Int) * 27280390865106966882312709307381016640180117773192394010349807499686767578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH3)) = q11EdgeS003G009082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 2 3 q11EdgeS003G009082P04LogH3 q11EdgeS003G009082P04LogH2 q11EdgeS003G009082P04LogH3_exact hBridge32
theorem q11EdgeS003G009082P04LogH1_exact : hsum (q11EdgeS003G009082P04LogY ^ 2) 1 5 = q11EdgeS003G009082P04LogH1 := by
  have hBridge1 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt2 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge6 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge8 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogH1 = N3.frac (31638768461690876475116123332887852258205657030769976567293815174861431922859375607214084363514574503) (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P04LogH2 = N3.frac (5604426655879600297538350601190455423079162553780577755237094882521735416032) (27280390865106966882312709307381016640180117773192394010349807499686767578125) := rfl
  have hInt19 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27280390865106966882312709307381016640180117773192394010349807499686767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125764344020131079521129 : Int) * (5604426655879600297538350601190455423079162553780577755237094882521735416032 : Int) * (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 : Int) = (704837041985634833081962785030771510282919001261344970126205264311542446158324356918907514149340128 : Int) * 3401776562439727620555625 * 27280390865106966882312709307381016640180117773192394010349807499686767578125 := rfl
  have hBridge23 : ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH2) = N3.frac (704837041985634833081962785030771510282919001261344970126205264311542446158324356918907514149340128) (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 + (704837041985634833081962785030771510282919001261344970126205264311542446158324356918907514149340128 : Int) * 3) * (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 : Int) = (31638768461690876475116123332887852258205657030769976567293815174861431922859375607214084363514574503 : Int) * 3 * 92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH2)) = N3.frac (31638768461690876475116123332887852258205657030769976567293815174861431922859375607214084363514574503) (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31638768461690876475116123332887852258205657030769976567293815174861431922859375607214084363514574503 : Int) * 92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 = (31638768461690876475116123332887852258205657030769976567293815174861431922859375607214084363514574503 : Int) * 92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH2)) = q11EdgeS003G009082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 1 4 q11EdgeS003G009082P04LogH2 q11EdgeS003G009082P04LogH1 q11EdgeS003G009082P04LogH2_exact hBridge32
theorem q11EdgeS003G009082P04LogH0_exact : hsum (q11EdgeS003G009082P04LogY ^ 2) 0 6 = q11EdgeS003G009082P04LogH0 := by
  have hBridge1 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt2 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge6 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge8 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P04LogH0 = N3.frac (319669997624202904846639120879042827977773015224309064073584748108393888500001411700094475878599359916577714447413752982002012) (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P04LogH1 = N3.frac (31638768461690876475116123332887852258205657030769976567293815174861431922859375607214084363514574503) (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125) := rfl
  have hInt19 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125764344020131079521129 : Int) * (31638768461690876475116123332887852258205657030769976567293815174861431922859375607214084363514574503 : Int) * (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 : Int) = (3979028961189364774530898852356043344411051961858553957280870192616161004712860885843448140305351249855366219245265433173887 : Int) * 3401776562439727620555625 * 92801794259115724926102481643571242243768214088525894791502829731649668430103153750885530548095703125 := rfl
  have hBridge23 : ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH1) = N3.frac (3979028961189364774530898852356043344411051961858553957280870192616161004712860885843448140305351249855366219245265433173887) (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 + (3979028961189364774530898852356043344411051961858553957280870192616161004712860885843448140305351249855366219245265433173887 : Int) * 1) * (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 : Int) = (319669997624202904846639120879042827977773015224309064073584748108393888500001411700094475878599359916577714447413752982002012 : Int) * 1 * 315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH1)) = N3.frac (319669997624202904846639120879042827977773015224309064073584748108393888500001411700094475878599359916577714447413752982002012) (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319669997624202904846639120879042827977773015224309064073584748108393888500001411700094475878599359916577714447413752982002012 : Int) * 315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 = (319669997624202904846639120879042827977773015224309064073584748108393888500001411700094475878599359916577714447413752982002012 : Int) * 315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P04LogY ^ 2) * q11EdgeS003G009082P04LogH1)) = q11EdgeS003G009082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 0 5 q11EdgeS003G009082P04LogH1 q11EdgeS003G009082P04LogH0 q11EdgeS003G009082P04LogH1_exact hBridge32
theorem q11EdgeS003G009082P04LogP0_exact : (q11EdgeS003G009082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P04LogP0 := by
  have hBridge1 : q11EdgeS003G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P04LogP1_exact : (q11EdgeS003G009082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P04LogP1 := by
  have hBridge1 : q11EdgeS003G009082P04LogP1 = N3.frac (125764344020131079521129) (3401776562439727620555625) := rfl
  have hBridge2 : q11EdgeS003G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt4 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge8 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge10 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125764344020131079521129 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1 * 3401776562439727620555625 := rfl
  have hBridge15 : (q11EdgeS003G009082P04LogP0 * (q11EdgeS003G009082P04LogY ^ 2)) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125764344020131079521129 : Int) * 3401776562439727620555625 = (125764344020131079521129 : Int) * 3401776562439727620555625 := rfl
  have hBridge19 : (q11EdgeS003G009082P04LogP0 * (q11EdgeS003G009082P04LogY ^ 2)) = q11EdgeS003G009082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 0 q11EdgeS003G009082P04LogP0 q11EdgeS003G009082P04LogP1 q11EdgeS003G009082P04LogP0_exact hBridge19
theorem q11EdgeS003G009082P04LogP2_exact : (q11EdgeS003G009082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P04LogP2 := by
  have hBridge1 : q11EdgeS003G009082P04LogP2 = N3.frac (15816670226813880020378506011438019407957434641) (11572083780764250070733669464802011718033719140625) := rfl
  have hBridge2 : q11EdgeS003G009082P04LogP1 = N3.frac (125764344020131079521129) (3401776562439727620555625) := rfl
  have hBridge3 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt4 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge8 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge10 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge9.trans hBridge8
  have hInt11 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11572083780764250070733669464802011718033719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125764344020131079521129 : Int) * (125764344020131079521129 : Int) * (11572083780764250070733669464802011718033719140625 : Int) = (15816670226813880020378506011438019407957434641 : Int) * 3401776562439727620555625 * 3401776562439727620555625 := rfl
  have hBridge15 : (q11EdgeS003G009082P04LogP1 * (q11EdgeS003G009082P04LogY ^ 2)) = N3.frac (15816670226813880020378506011438019407957434641) (11572083780764250070733669464802011718033719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11572083780764250070733669464802011718033719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11572083780764250070733669464802011718033719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15816670226813880020378506011438019407957434641 : Int) * 11572083780764250070733669464802011718033719140625 = (15816670226813880020378506011438019407957434641 : Int) * 11572083780764250070733669464802011718033719140625 := rfl
  have hBridge19 : (q11EdgeS003G009082P04LogP1 * (q11EdgeS003G009082P04LogY ^ 2)) = q11EdgeS003G009082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 1 q11EdgeS003G009082P04LogP1 q11EdgeS003G009082P04LogP2 q11EdgeS003G009082P04LogP1_exact hBridge19
theorem q11EdgeS003G009082P04LogP3_exact : (q11EdgeS003G009082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P04LogP3 := by
  have hBridge1 : q11EdgeS003G009082P04LogP3 = N3.frac (1989173155657985476953073115844610803059099279088048465444757596029689) (39365643383992737203914443444994252006031915978632603189537961760009765625) := rfl
  have hBridge2 : q11EdgeS003G009082P04LogP2 = N3.frac (15816670226813880020378506011438019407957434641) (11572083780764250070733669464802011718033719140625) := rfl
  have hBridge3 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt4 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge8 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge10 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge9.trans hBridge8
  have hInt11 : (11572083780764250070733669464802011718033719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39365643383992737203914443444994252006031915978632603189537961760009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15816670226813880020378506011438019407957434641 : Int) * (125764344020131079521129 : Int) * (39365643383992737203914443444994252006031915978632603189537961760009765625 : Int) = (1989173155657985476953073115844610803059099279088048465444757596029689 : Int) * 11572083780764250070733669464802011718033719140625 * 3401776562439727620555625 := rfl
  have hBridge15 : (q11EdgeS003G009082P04LogP2 * (q11EdgeS003G009082P04LogY ^ 2)) = N3.frac (1989173155657985476953073115844610803059099279088048465444757596029689) (39365643383992737203914443444994252006031915978632603189537961760009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39365643383992737203914443444994252006031915978632603189537961760009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39365643383992737203914443444994252006031915978632603189537961760009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1989173155657985476953073115844610803059099279088048465444757596029689 : Int) * 39365643383992737203914443444994252006031915978632603189537961760009765625 = (1989173155657985476953073115844610803059099279088048465444757596029689 : Int) * 39365643383992737203914443444994252006031915978632603189537961760009765625 := rfl
  have hBridge19 : (q11EdgeS003G009082P04LogP2 * (q11EdgeS003G009082P04LogY ^ 2)) = q11EdgeS003G009082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 2 q11EdgeS003G009082P04LogP2 q11EdgeS003G009082P04LogP3 q11EdgeS003G009082P04LogP2_exact hBridge19
theorem q11EdgeS003G009082P04LogP4_exact : (q11EdgeS003G009082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P04LogP4 := by
  have hBridge1 : q11EdgeS003G009082P04LogP4 = N3.frac (250167057063780634848376379250518791388962865653003685940416507129263635659300836865786798881) (133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625) := rfl
  have hBridge2 : q11EdgeS003G009082P04LogP3 = N3.frac (1989173155657985476953073115844610803059099279088048465444757596029689) (39365643383992737203914443444994252006031915978632603189537961760009765625) := rfl
  have hBridge3 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt4 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge8 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge10 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge9.trans hBridge8
  have hInt11 : (39365643383992737203914443444994252006031915978632603189537961760009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1989173155657985476953073115844610803059099279088048465444757596029689 : Int) * (125764344020131079521129 : Int) * (133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625 : Int) = (250167057063780634848376379250518791388962865653003685940416507129263635659300836865786798881 : Int) * 39365643383992737203914443444994252006031915978632603189537961760009765625 * 3401776562439727620555625 := rfl
  have hBridge15 : (q11EdgeS003G009082P04LogP3 * (q11EdgeS003G009082P04LogY ^ 2)) = N3.frac (250167057063780634848376379250518791388962865653003685940416507129263635659300836865786798881) (133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (250167057063780634848376379250518791388962865653003685940416507129263635659300836865786798881 : Int) * 133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625 = (250167057063780634848376379250518791388962865653003685940416507129263635659300836865786798881 : Int) * 133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625 := rfl
  have hBridge19 : (q11EdgeS003G009082P04LogP3 * (q11EdgeS003G009082P04LogY ^ 2)) = q11EdgeS003G009082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 3 q11EdgeS003G009082P04LogP3 q11EdgeS003G009082P04LogP4 q11EdgeS003G009082P04LogP3_exact hBridge19
theorem q11EdgeS003G009082P04LogP5_exact : (q11EdgeS003G009082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P04LogP5 := by
  have hBridge1 : q11EdgeS003G009082P04LogP5 = N3.frac (31462095827073070620927379080930463829031452362089478606144338109725036190113560652127324224335951324461131313056649) (455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625) := rfl
  have hBridge2 : q11EdgeS003G009082P04LogP4 = N3.frac (250167057063780634848376379250518791388962865653003685940416507129263635659300836865786798881) (133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625) := rfl
  have hBridge3 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt4 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge8 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge10 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge9.trans hBridge8
  have hInt11 : (133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (250167057063780634848376379250518791388962865653003685940416507129263635659300836865786798881 : Int) * (125764344020131079521129 : Int) * (455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625 : Int) = (31462095827073070620927379080930463829031452362089478606144338109725036190113560652127324224335951324461131313056649 : Int) * 133913123029027020095385976397649700207457740387483253667392250695021166565805416667944488525390625 * 3401776562439727620555625 := rfl
  have hBridge15 : (q11EdgeS003G009082P04LogP4 * (q11EdgeS003G009082P04LogY ^ 2)) = N3.frac (31462095827073070620927379080930463829031452362089478606144338109725036190113560652127324224335951324461131313056649) (455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31462095827073070620927379080930463829031452362089478606144338109725036190113560652127324224335951324461131313056649 : Int) * 455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625 = (31462095827073070620927379080930463829031452362089478606144338109725036190113560652127324224335951324461131313056649 : Int) * 455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625 := rfl
  have hBridge19 : (q11EdgeS003G009082P04LogP4 * (q11EdgeS003G009082P04LogY ^ 2)) = q11EdgeS003G009082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 4 q11EdgeS003G009082P04LogP4 q11EdgeS003G009082P04LogP5 q11EdgeS003G009082P04LogP4_exact hBridge19
theorem q11EdgeS003G009082P04LogP6_exact : (q11EdgeS003G009082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P04LogP6 := by
  have hBridge1 : q11EdgeS003G009082P04LogP6 = N3.frac (3956809843190348119702793361461773034228291455600520091949068688576198649256869387522938628725876185037966437441279740980878032536169436721) (1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625) := rfl
  have hBridge2 : q11EdgeS003G009082P04LogP5 = N3.frac (31462095827073070620927379080930463829031452362089478606144338109725036190113560652127324224335951324461131313056649) (455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625) := rfl
  have hBridge3 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hInt4 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge8 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge10 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge9.trans hBridge8
  have hInt11 : (455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31462095827073070620927379080930463829031452362089478606144338109725036190113560652127324224335951324461131313056649 : Int) * (125764344020131079521129 : Int) * (1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625 : Int) = (3956809843190348119702793361461773034228291455600520091949068688576198649256869387522938628725876185037966437441279740980878032536169436721 : Int) * 455542523323251861575913740298249328475269788257504343602170098002565263340964719789684022710380964887045235538482666015625 * 3401776562439727620555625 := rfl
  have hBridge15 : (q11EdgeS003G009082P04LogP5 * (q11EdgeS003G009082P04LogY ^ 2)) = N3.frac (3956809843190348119702793361461773034228291455600520091949068688576198649256869387522938628725876185037966437441279740980878032536169436721) (1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3956809843190348119702793361461773034228291455600520091949068688576198649256869387522938628725876185037966437441279740980878032536169436721 : Int) * 1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625 = (3956809843190348119702793361461773034228291455600520091949068688576198649256869387522938628725876185037966437441279740980878032536169436721 : Int) * 1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625 := rfl
  have hBridge19 : (q11EdgeS003G009082P04LogP5 * (q11EdgeS003G009082P04LogY ^ 2)) = q11EdgeS003G009082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04LogY ^ 2) 5 q11EdgeS003G009082P04LogP5 q11EdgeS003G009082P04LogP6 q11EdgeS003G009082P04LogP5_exact hBridge19
def q11EdgeS003G009082P04LogPositive : QI := ⟨((1096097294285 : Rat) / 1099511627776), ((1096097296529 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P04LogPositive_exact : logPos q11EdgeS003G009082P04LogArgument q11EdgeS003G009082P04LogK = q11EdgeS003G009082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P04LogArgument q11EdgeS003G009082P04LogK q11EdgeS003G009082P04LogDown q11EdgeS003G009082P04LogUp q11EdgeS003G009082P04LogY q11EdgeS003G009082P04LogH0 q11EdgeS003G009082P04LogP6 q11EdgeS003G009082P04LogPositive
    q11EdgeS003G009082P04LogDown_exact q11EdgeS003G009082P04LogUp_exact q11EdgeS003G009082P04LogY_exact q11EdgeS003G009082P04LogH0_exact q11EdgeS003G009082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P04LogDown = N3.frac (744878938899) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P04LogUp = N3.frac (186219734725) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G009082P04LogY = N3.frac (-354632688877) (1844390566675) := rfl
  have hBridge7 : q11EdgeS003G009082P04LogH0 = N3.frac (319669997624202904846639120879042827977773015224309064073584748108393888500001411700094475878599359916577714447413752982002012) (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125) := rfl
  have hBridge8 : q11EdgeS003G009082P04LogP6 = N3.frac (3956809843190348119702793361461773034228291455600520091949068688576198649256869387522938628725876185037966437441279740980878032536169436721) (1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (744878938899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 744878938898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1844390566675 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1844390566674 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-354632688877 : Int) * 1 < (0 : Int) * 1844390566675 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354632688876 rfl
  have hBridge16 : q11EdgeS003G009082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082P04LogY) = N3.frac (354632688877) (1844390566675) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-354632688877) (1844390566675))
  have hInt18 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-354632688877 : Int) * (319669997624202904846639120879042827977773015224309064073584748108393888500001411700094475878599359916577714447413752982002012 : Int) * (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 : Int) = (-113365430810775277919597806753794389963799808779368580686898638210016464132589228849500391895761708027827049282221429438557250502184020524 : Int) * 1844390566675 * 315690968663013540072108222026686784633361963262450510116303877915777727495288550814251027738294008666722348228168487548828125 := rfl
  have hBridge22 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0) = N3.frac (-113365430810775277919597806753794389963799808779368580686898638210016464132589228849500391895761708027827049282221429438557250502184020524) (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-113365430810775277919597806753794389963799808779368580686898638210016464132589228849500391895761708027827049282221429438557250502184020524 : Int) * (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 : Int) = (-226730861621550555839195613507588779927599617558737161373797276420032928265178457699000783791523416055654098564442858877114501004368041048 : Int) * 1 * 582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) = N3.frac (-226730861621550555839195613507588779927599617558737161373797276420032928265178457699000783791523416055654098564442858877114501004368041048) (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2858166996104750325153593130243748261318221288279042119284260085861848537335973736641224491140148855307445332705501025195087118453066521506588160991668701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354632688877 : Int) * (3956809843190348119702793361461773034228291455600520091949068688576198649256869387522938628725876185037966437441279740980878032536169436721 : Int) * (2858166996104750325153593130243748261318221288279042119284260085861848537335973736641224491140148855307445332705501025195087118453066521506588160991668701171875 : Int) = (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317 : Int) * 1844390566675 * 1549653879035691162174650591753167269174176301651324492661504999974789863652442136095715667022957858735300415790119176166267960915625095367431640625 := rfl
  have hBridge32 : ((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) = N3.frac (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317) (2858166996104750325153593130243748261318221288279042119284260085861848537335973736641224491140148855307445332705501025195087118453066521506588160991668701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1844390566675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-354632688877 : Int) * (-354632688877 : Int) * (3401776562439727620555625 : Int) = (125764344020131079521129 : Int) * 1844390566675 * 1844390566675 := rfl
  have hBridge37 : (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) = N3.frac (125764344020131079521129) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082P04LogY ^ 2) = (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogY) := pow_two q11EdgeS003G009082P04LogY
  have hBridge39 : (q11EdgeS003G009082P04LogY ^ 2) = N3.frac (125764344020131079521129) (3401776562439727620555625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3401776562439727620555625 - (125764344020131079521129 : Int) * 1) * (3401776562439727620555625 : Int) = (3276012218419596541034496 : Int) * 1 * 3401776562439727620555625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2)) = N3.frac (3276012218419596541034496) (3401776562439727620555625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2858166996104750325153593130243748261318221288279042119284260085861848537335973736641224491140148855307445332705501025195087118453066521506588160991668701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3401776562439727620555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2752500003941307412945451799784414359052531339334746695188468248662900983957307104164594683225622399582239981526028473853648919070947409920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3276012218419596541034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317 : Int) * 3401776562439727620555625 * (2752500003941307412945451799784414359052531339334746695188468248662900983957307104164594683225622399582239981526028473853648919070947409920000000000000000000000 : Int) = (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317 : Int) * 2858166996104750325153593130243748261318221288279042119284260085861848537335973736641224491140148855307445332705501025195087118453066521506588160991668701171875 * (3276012218419596541034496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))) = N3.frac (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317) (2752500003941307412945451799784414359052531339334746695188468248662900983957307104164594683225622399582239981526028473853648919070947409920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2752500003941307412945451799784414359052531339334746695188468248662900983957307104164594683225622399582239981526028473853648919070947409920000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317 : Int) * (1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000 : Int) = (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317 : Int) * 1 * 2752500003941307412945451799784414359052531339334746695188468248662900983957307104164594683225622399582239981526028473853648919070947409920000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2)))) = N3.frac (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317) (1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G009082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G009082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G009082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((186219734725 : Int) * 1099511627776 - (744878938899 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G009082P04LogUp - q11EdgeS003G009082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (744878938899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (744878938899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (744878938899 : Int) = (1 : Int) * 1099511627776 * (744878938899 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082P04LogUp - q11EdgeS003G009082P04LogDown) / q11EdgeS003G009082P04LogDown) = N3.frac (1) (744878938899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-226730861621550555839195613507588779927599617558737161373797276420032928265178457699000783791523416055654098564442858877114501004368041048 : Int) * 1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000 - (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317 : Int) * 582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375) * (63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 : Int) = (-24759102496995238680365168181333963386305458334521641474586492793203392214939418971839706257541297558930174159475354967889789263986108927488910644025121117883439 : Int) * 582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 * 1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) = N3.frac (-24759102496995238680365168181333963386305458334521641474586492793203392214939418971839706257541297558930174159475354967889789263986108927488910644025121117883439) (63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24759102496995238680365168181333963386305458334521641474586492793203392214939418971839706257541297558930174159475354967889789263986108927488910644025121117883439 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000) * (63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 : Int) = (63385305418714549354647968074209604391642922353041687157196688133863245319060792188964890814171782082591555801598642571624630403112554055595671809276976929125329 : Int) * 63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) + ((q11EdgeS003G009082P04LogK : Rat) * L2.lo)) = N3.frac (63385305418714549354647968074209604391642922353041687157196688133863245319060792188964890814171782082591555801598642571624630403112554055595671809276976929125329) (63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-226730861621550555839195613507588779927599617558737161373797276420032928265178457699000783791523416055654098564442858877114501004368041048 : Int) * 1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000 + (1403214114065573881823882671863093958376269955565256700967561508765745459689259008760447840421708664047792834041881442339994866118683259102034732052317 : Int) * 582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375) * (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Int) = (-123795511836691272703530707504036022530777882902771487901783868119003544024922692482760869240379585519821468007296485512099719958852916490612887514985559381246741 : Int) * 582257444586555210286793503985727555682660153532021628102552529545581300738378978628935985715933230242573393063438358947560787200927734375 * 1376250001970653706472725899892207179526265669667373347594234124331450491978653552082297341612811199791119990763014236926824459535473704960000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) = N3.frac (-123795511836691272703530707504036022530777882902771487901783868119003544024922692482760869240379585519821468007296485512099719958852916490612887514985559381246741) (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (744878938899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-123795511836691272703530707504036022530777882902771487901783868119003544024922692482760869240379585519821468007296485512099719958852916490612887514985559381246741 : Int) * 744878938899 + (1 : Int) * 317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000) * (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Int) = (-123795511836264473483076002544978071660535929537024621672245330001633493866241886863052200932707664371588515453481191070271500907334336000372887514985559381246741 : Int) * 317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 * 744878938899 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) + ((q11EdgeS003G009082P04LogUp - q11EdgeS003G009082P04LogDown) / q11EdgeS003G009082P04LogDown)) = N3.frac (-123795511836264473483076002544978071660535929537024621672245330001633493866241886863052200932707664371588515453481191070271500907334336000372887514985559381246741) (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-123795511836264473483076002544978071660535929537024621672245330001633493866241886863052200932707664371588515453481191070271500907334336000372887514985559381246741 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000) * (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Int) = (316926527742284466692625506233650209241596373266542221203611709373086020290347705106411914553151871777082155723713915401604094863891491492510217651830319705488619 : Int) * 317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) + ((q11EdgeS003G009082P04LogUp - q11EdgeS003G009082P04LogDown) / q11EdgeS003G009082P04LogDown)) + ((q11EdgeS003G009082P04LogK : Rat) * L2.hi)) = N3.frac (316926527742284466692625506233650209241596373266542221203611709373086020290347705106411914553151871777082155723713915401604094863891491492510217651830319705488619) (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1096097294285 : Int) * 63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 ≤ (63385305418714549354647968074209604391642922353041687157196688133863245319060792188964890814171782082591555801598642571624630403112554055595671809276976929125329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16861025972558697787681195513241321445333263462201459171015050168321545224610780568463975635080320083788681074116511490316312220965764422083920982988272701538304 rfl
  have hInt115 : (63385305418714549354647968074209604391642922353041687157196688133863245319060792188964890814171782082591555801598642571624630403112554055595671809276976929125329 : Int) * 1099511627776 < ((1096097294285 : Int)+1) * 63582750091044201239039936575019971694113473938632648658853616544113012729413794106202137182511877430349743573251257746019290030538885169152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46721724118485503451358741061778650248780210476431189487838566375791467504803013537738161547431557346561062499134746255702977809573120747068079017011727298461695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) + ((q11EdgeS003G009082P04LogK : Rat) * L2.lo))) = N3.frac (1096097294285) 1099511627776 := root129_rdn_cert (1096097294285 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1096097296529 : Int)-1) * 317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 < (316926527742284466692625506233650209241596373266542221203611709373086020290347705106411914553151871777082155723713915401604094863891491492510217651830319705488619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269841984734413563616883391806312040105776095186202274566409121831418852380078048861359350680567110670071693922761824246382012333659211154723245132280398132281343 rfl
  have hInt119 : (316926527742284466692625506233650209241596373266542221203611709373086020290347705106411914553151871777082155723713915401604094863891491492510217651830319705488619 : Int) * 1099511627776 ≤ (1096097296529 : Int) * 317913750455221006195199682875099858470567369693163243294268082720565063647068970531010685912559387151748717866256288730096450152694425845760000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48071765720807442578316291068787818364791274506960968727858960889146211266990921669651335231992276481677023943494464483714437819035214691036754867719601867718656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) + ((q11EdgeS003G009082P04LogUp - q11EdgeS003G009082P04LogDown) / q11EdgeS003G009082P04LogDown)) + ((q11EdgeS003G009082P04LogK : Rat) * L2.hi))) = N3.frac (1096097296529) 1099511627776 := root129_rup_cert (1096097296529 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082P04LogPositive.lo = N3.frac (1096097294285) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G009082P04LogPositive.hi = N3.frac (1096097296529) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1096097294285 : Int) * 1099511627776 = (1096097294285 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) + ((q11EdgeS003G009082P04LogK : Rat) * L2.lo))) = q11EdgeS003G009082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1096097296529 : Int) * 1099511627776 = (1096097296529 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082P04LogY * q11EdgeS003G009082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P04LogY) * q11EdgeS003G009082P04LogP6) / ((1 : Rat) - (q11EdgeS003G009082P04LogY ^ 2))))) + ((q11EdgeS003G009082P04LogUp - q11EdgeS003G009082P04LogDown) / q11EdgeS003G009082P04LogDown)) + ((q11EdgeS003G009082P04LogK : Rat) * L2.hi))) = q11EdgeS003G009082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082P04LogValue : QI := ⟨((1096097294285 : Rat) / 1099511627776), ((1096097296529 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P04LogValue_exact : logI q11EdgeS003G009082P04LogArgument = q11EdgeS003G009082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P04LogArgument q11EdgeS003G009082P04LogK q11EdgeS003G009082P04LogPositive q11EdgeS003G009082P04LogValue q11EdgeS003G009082P04LogK_exact q11EdgeS003G009082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P04LogArgument = N3.frac (69195367087289742698772239646226116152643641) (25534723405234863247855550288765616025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25534723405234863247855550288765616025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534723405234863247855550288765616024999999 rfl
  have hInt7 : (0 : Int) * 25534723405234863247855550288765616025000000 < (69195367087289742698772239646226116152643641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69195367087289742698772239646226116152643640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P04LogPositive.lo = N3.frac (1096097294285) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G009082P04LogPositive.hi = N3.frac (1096097296529) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G009082P04LogValue.lo = N3.frac (1096097294285) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G009082P04LogValue.hi = N3.frac (1096097296529) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1096097294285 : Int) * 1099511627776 = (1096097294285 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G009082P04LogPositive.lo = q11EdgeS003G009082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1096097296529 : Int) * 1099511627776 = (1096097296529 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G009082P04LogPositive.hi = q11EdgeS003G009082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P04AtanMagnitude : Rat := ((8234118876025109843371 : Rat) / 1180954454150000000000)
def q11EdgeS003G009082P04AtanReduced : Rat := ((1180954454150000000000 : Rat) / 8234118876025109843371)
def q11EdgeS003G009082P04AtanRatio : Rat := ((-3510301059425109843371 : Rat) / 34117429958250439373484)
def q11EdgeS003G009082P04AtanDown : Rat := ((-113127420107 : Rat) / 1099511627776)
def q11EdgeS003G009082P04AtanUp : Rat := ((-56563710053 : Rat) / 549755813888)
def q11EdgeS003G009082P04AtanIndex : Nat := 1
theorem q11EdgeS003G009082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P04AtanArgument = q11EdgeS003G009082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P04AtanArgument = N3.frac (8234118876025109843371) (1180954454150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (0 : Int) * 1180954454150000000000 ≤ (8234118876025109843371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8234118876025109843371 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P04AtanMagnitude = N3.frac (8234118876025109843371) (1180954454150000000000) := rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8234118876025109843371 : Int) * 1180954454150000000000 = (8234118876025109843371 : Int) * 1180954454150000000000 := rfl
  have hBridge11 : q11EdgeS003G009082P04AtanArgument = q11EdgeS003G009082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P04AtanMagnitude = q11EdgeS003G009082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P04AtanMagnitude = N3.frac (8234118876025109843371) (1180954454150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt5 : (1 : Int) * 1180954454150000000000 < (8234118876025109843371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7053164421875109843370 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1180954454150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1180954454150000000000 * (8234118876025109843371 : Int) = (1180954454150000000000 : Int) * 1 * (8234118876025109843371 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P04AtanMagnitude) = N3.frac (1180954454150000000000) (8234118876025109843371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P04AtanReduced = N3.frac (1180954454150000000000) (8234118876025109843371) := rfl
  have hInt14 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1180954454150000000000 : Int) * 8234118876025109843371 = (1180954454150000000000 : Int) * 8234118876025109843371 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P04AtanMagnitude) = q11EdgeS003G009082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P04AtanIndex_exact : atIdx q11EdgeS003G009082P04AtanReduced = q11EdgeS003G009082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P04AtanReduced = N3.frac (1180954454150000000000) (8234118876025109843371) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8234118876025109843371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8234118876025109843370 rfl
  have hInt12 : (1 : Int) * 8234118876025109843371 ≤ (1180954454150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1213516757174890156629 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G009082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8234118876025109843371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8234118876025109843370 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1180954454150000000000 : Int) * 8 < (3 : Int) * 8234118876025109843371 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15254720994875329530112 rfl
  have hBridge25 : q11EdgeS003G009082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G009082P04AtanIndex]
theorem q11EdgeS003G009082P04AtanRatio_exact : (q11EdgeS003G009082P04AtanReduced - (q11EdgeS003G009082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P04AtanReduced * ((q11EdgeS003G009082P04AtanIndex : Rat) / 4)) = q11EdgeS003G009082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P04AtanReduced = N3.frac (1180954454150000000000) (8234118876025109843371) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G009082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G009082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32936475504100439373484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1180954454150000000000 : Int) * 4 - (1 : Int) * 8234118876025109843371) * (32936475504100439373484 : Int) = (-3510301059425109843371 : Int) * 8234118876025109843371 * 4 := rfl
  have hBridge16 : (q11EdgeS003G009082P04AtanReduced - ((q11EdgeS003G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3510301059425109843371) (32936475504100439373484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1180954454150000000000 : Int) * (1 : Int) * (8234118876025109843371 : Int) = (295238613537500000000 : Int) * 8234118876025109843371 * 4 := rfl
  have hBridge22 : (q11EdgeS003G009082P04AtanReduced * ((q11EdgeS003G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (295238613537500000000) (8234118876025109843371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8234118876025109843371 + (295238613537500000000 : Int) * 1) * (8234118876025109843371 : Int) = (8529357489562609843371 : Int) * 1 * 8234118876025109843371 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P04AtanReduced * ((q11EdgeS003G009082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8529357489562609843371) (8234118876025109843371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32936475504100439373484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8234118876025109843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34117429958250439373484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8529357489562609843371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3510301059425109843371 : Int) * 8234118876025109843371 * (34117429958250439373484 : Int) = (-3510301059425109843371 : Int) * 32936475504100439373484 * (8529357489562609843371 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P04AtanReduced - ((q11EdgeS003G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P04AtanReduced * ((q11EdgeS003G009082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3510301059425109843371) (34117429958250439373484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P04AtanRatio = N3.frac (-3510301059425109843371) (34117429958250439373484) := rfl
  have hInt35 : (34117429958250439373484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34117429958250439373484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3510301059425109843371 : Int) * 34117429958250439373484 = (-3510301059425109843371 : Int) * 34117429958250439373484 := rfl
  have hBridge38 : ((q11EdgeS003G009082P04AtanReduced - ((q11EdgeS003G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P04AtanReduced * ((q11EdgeS003G009082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P04AtanDown_exact : rdn q11EdgeS003G009082P04AtanRatio = q11EdgeS003G009082P04AtanDown := by
  have hBridge1 : q11EdgeS003G009082P04AtanRatio = N3.frac (-3510301059425109843371) (34117429958250439373484) := rfl
  have hInt2 : 0 < (34117429958250439373484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113127420107 : Int) * 34117429958250439373484 ≤ (-3510301059425109843371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25825095069009731169892 rfl
  have hInt4 : (-3510301059425109843371 : Int) * 1099511627776 < ((-113127420107 : Int)+1) * 34117429958250439373484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8292334889240708203591 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P04AtanRatio) = N3.frac (-113127420107) 1099511627776 := root129_rdn_cert (-113127420107 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113127420107 : Int) * 1099511627776 = (-113127420107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P04AtanRatio) = q11EdgeS003G009082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P04AtanUp_exact : rup q11EdgeS003G009082P04AtanRatio = q11EdgeS003G009082P04AtanUp := by
  have hBridge1 : q11EdgeS003G009082P04AtanRatio = N3.frac (-3510301059425109843371) (34117429958250439373484) := rfl
  have hInt2 : 0 < (34117429958250439373484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113127420106 : Int)-1) * 34117429958250439373484 < (-3510301059425109843371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25825095069009731169891 rfl
  have hInt4 : (-3510301059425109843371 : Int) * 1099511627776 ≤ (-113127420106 : Int) * 34117429958250439373484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8292334889240708203592 rfl
  have hBridge5 : (rup q11EdgeS003G009082P04AtanRatio) = N3.frac (-113127420106) 1099511627776 := root129_rup_cert (-113127420106 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P04AtanUp = N3.frac (-56563710053) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113127420106 : Int) * 549755813888 = (-56563710053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P04AtanRatio) = q11EdgeS003G009082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P04AtanH0 : Rat := ((8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G009082P04AtanH1 : Rat := ((2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G009082P04AtanH2 : Rat := ((1215242094345497528069380657764116224970413304646592514536114644632102995213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G009082P04AtanH3 : Rat := ((143507666766482570304685554714976914340572185434639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G009082P04AtanH4 : Rat := ((13183003697140329910744895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G009082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P04AtanP1 : Rat := ((12797813180065667891449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G009082P04AtanP2 : Rat := ((163784022191862523213381955267607357647319601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G009082P04AtanP3 : Rat := ((2096077317891186039718651374723463477666529195058079083584277991849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G009082P04AtanP4 : Rat := ((26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G009082P04AtanP5 : Rat := ((343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G009082P04AtanP6 : Rat := ((4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G009082P04AtanH6_exact : hsum (-q11EdgeS003G009082P04AtanDown ^ 2) 6 0 = q11EdgeS003G009082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge8 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (-12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P04AtanH5_exact : hsum (-q11EdgeS003G009082P04AtanDown ^ 2) 5 1 = q11EdgeS003G009082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge8 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (-12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12797813180065667891449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH6)) = q11EdgeS003G009082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P04AtanDown ^ 2) 5 0 q11EdgeS003G009082P04AtanH6 q11EdgeS003G009082P04AtanH5 q11EdgeS003G009082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7011a8633375507b : q11EdgeS003G009082P04AtanH4 = N3.frac (13183003697140329910744895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanH4_exact : hsum (-q11EdgeS003G009082P04AtanDown ^ 2) 4 2 = q11EdgeS003G009082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge8 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (-12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P04AtanH4 = N3.frac (13183003697140329910744895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7011a8633375507b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12797813180065667891449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12797813180065667891449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH5) = N3.frac (-12797813180065667891449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12797813180065667891449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13183003697140329910744895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH5)) = N3.frac (13183003697140329910744895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13183003697140329910744895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13183003697140329910744895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH5)) = q11EdgeS003G009082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P04AtanDown ^ 2) 4 1 q11EdgeS003G009082P04AtanH5 q11EdgeS003G009082P04AtanH4 q11EdgeS003G009082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0e4d22a21285ee0 : q11EdgeS003G009082P04AtanH3 = N3.frac (143507666766482570304685554714976914340572185434639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanH3_exact : hsum (-q11EdgeS003G009082P04AtanDown ^ 2) 3 3 = q11EdgeS003G009082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge8 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (-12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P04AtanH3 = N3.frac (143507666766482570304685554714976914340572185434639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0e4d22a21285ee0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P04AtanH4 = N3.frac (13183003697140329910744895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7011a8633375507b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12797813180065667891449 : Int) * (13183003697140329910744895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-168713618468116942497034817705014943623590902855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH4) = N3.frac (-168713618468116942497034817705014943623590902855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-168713618468116942497034817705014943623590902855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143507666766482570304685554714976914340572185434639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH4)) = N3.frac (143507666766482570304685554714976914340572185434639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143507666766482570304685554714976914340572185434639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143507666766482570304685554714976914340572185434639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH4)) = q11EdgeS003G009082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P04AtanDown ^ 2) 3 2 q11EdgeS003G009082P04AtanH4 q11EdgeS003G009082P04AtanH3 q11EdgeS003G009082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e8c389a2ed0e1194 : q11EdgeS003G009082P04AtanH2 = N3.frac (1215242094345497528069380657764116224970413304646592514536114644632102995213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanH2_exact : hsum (-q11EdgeS003G009082P04AtanDown ^ 2) 2 4 = q11EdgeS003G009082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge8 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (-12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P04AtanH2 = N3.frac (1215242094345497528069380657764116224970413304646592514536114644632102995213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8c389a2ed0e1194
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P04AtanH3 = N3.frac (143507666766482570304685554714976914340572185434639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d0e4d22a21285ee0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12797813180065667891449 : Int) * (143507666766482570304685554714976914340572185434639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1836584309184562466368902050145261299606607177642284688431690572736501911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH3) = N3.frac (-1836584309184562466368902050145261299606607177642284688431690572736501911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1836584309184562466368902050145261299606607177642284688431690572736501911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215242094345497528069380657764116224970413304646592514536114644632102995213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH3)) = N3.frac (1215242094345497528069380657764116224970413304646592514536114644632102995213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215242094345497528069380657764116224970413304646592514536114644632102995213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215242094345497528069380657764116224970413304646592514536114644632102995213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH3)) = q11EdgeS003G009082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P04AtanDown ^ 2) 2 3 q11EdgeS003G009082P04AtanH3 q11EdgeS003G009082P04AtanH2 q11EdgeS003G009082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6814a3fef0bf71b1 : q11EdgeS003G009082P04AtanH1 = N3.frac (2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanH1_exact : hsum (-q11EdgeS003G009082P04AtanDown ^ 2) 1 5 = q11EdgeS003G009082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge8 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (-12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P04AtanH1 = N3.frac (2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6814a3fef0bf71b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P04AtanH2 = N3.frac (1215242094345497528069380657764116224970413304646592514536114644632102995213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8c389a2ed0e1194
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12797813180065667891449 : Int) * (1215242094345497528069380657764116224970413304646592514536114644632102995213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15552441291985414124319475284745833874552914703562293688745827389616037494328328457370235050633637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH2) = N3.frac (-15552441291985414124319475284745833874552914703562293688745827389616037494328328457370235050633637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15552441291985414124319475284745833874552914703562293688745827389616037494328328457370235050633637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH2)) = N3.frac (2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH2)) = q11EdgeS003G009082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P04AtanDown ^ 2) 1 4 q11EdgeS003G009082P04AtanH2 q11EdgeS003G009082P04AtanH1 q11EdgeS003G009082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1910ff3804d475a2 : q11EdgeS003G009082P04AtanH0 = N3.frac (8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanH0_exact : hsum (-q11EdgeS003G009082P04AtanDown ^ 2) 0 6 = q11EdgeS003G009082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge8 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (-12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P04AtanH0 = N3.frac (8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1910ff3804d475a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P04AtanH1 = N3.frac (2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6814a3fef0bf71b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12797813180065667891449 : Int) * (2451512585196665731041930595341086858491570808618371655600087229645047745782311506819150975361111643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31374000073926747247113306515244207721130470250392559259919065540248163703853417743006245208500393473761210692948494040707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH1) = N3.frac (-31374000073926747247113306515244207721130470250392559259919065540248163703853417743006245208500393473761210692948494040707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31374000073926747247113306515244207721130470250392559259919065540248163703853417743006245208500393473761210692948494040707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH1)) = N3.frac (8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P04AtanDown ^ 2)) * q11EdgeS003G009082P04AtanH1)) = q11EdgeS003G009082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P04AtanDown ^ 2) 0 5 q11EdgeS003G009082P04AtanH1 q11EdgeS003G009082P04AtanH0 q11EdgeS003G009082P04AtanH1_exact hBridge33
theorem q11EdgeS003G009082P04AtanP0_exact : (q11EdgeS003G009082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_06d0e0b645974191 : q11EdgeS003G009082P04AtanP1 = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanP1_exact : (q11EdgeS003G009082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P04AtanP1 = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06d0e0b645974191
  have hBridge2 : q11EdgeS003G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge10 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12797813180065667891449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P04AtanP0 * (q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12797813180065667891449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12797813180065667891449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P04AtanP0 * (q11EdgeS003G009082P04AtanDown ^ 2)) = q11EdgeS003G009082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04AtanDown ^ 2) 0 q11EdgeS003G009082P04AtanP0 q11EdgeS003G009082P04AtanP1 q11EdgeS003G009082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_784253e27557f834 : q11EdgeS003G009082P04AtanP2 = N3.frac (163784022191862523213381955267607357647319601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanP2_exact : (q11EdgeS003G009082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P04AtanP2 = N3.frac (163784022191862523213381955267607357647319601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_784253e27557f834
  have hBridge2 : q11EdgeS003G009082P04AtanP1 = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06d0e0b645974191
  have hBridge3 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge10 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12797813180065667891449 : Int) * (12797813180065667891449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (163784022191862523213381955267607357647319601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P04AtanP1 * (q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (163784022191862523213381955267607357647319601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163784022191862523213381955267607357647319601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (163784022191862523213381955267607357647319601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P04AtanP1 * (q11EdgeS003G009082P04AtanDown ^ 2)) = q11EdgeS003G009082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04AtanDown ^ 2) 1 q11EdgeS003G009082P04AtanP1 q11EdgeS003G009082P04AtanP2 q11EdgeS003G009082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_03f9775443fc9b42 : q11EdgeS003G009082P04AtanP3 = N3.frac (2096077317891186039718651374723463477666529195058079083584277991849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanP3_exact : (q11EdgeS003G009082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P04AtanP3 = N3.frac (2096077317891186039718651374723463477666529195058079083584277991849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03f9775443fc9b42
  have hBridge2 : q11EdgeS003G009082P04AtanP2 = N3.frac (163784022191862523213381955267607357647319601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_784253e27557f834
  have hBridge3 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge10 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163784022191862523213381955267607357647319601 : Int) * (12797813180065667891449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2096077317891186039718651374723463477666529195058079083584277991849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P04AtanP2 * (q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (2096077317891186039718651374723463477666529195058079083584277991849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2096077317891186039718651374723463477666529195058079083584277991849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2096077317891186039718651374723463477666529195058079083584277991849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P04AtanP2 * (q11EdgeS003G009082P04AtanDown ^ 2)) = q11EdgeS003G009082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04AtanDown ^ 2) 2 q11EdgeS003G009082P04AtanP2 q11EdgeS003G009082P04AtanP3 q11EdgeS003G009082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_481e6b35ef8c48fa : q11EdgeS003G009082P04AtanP4 = N3.frac (26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanP4_exact : (q11EdgeS003G009082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P04AtanP4 = N3.frac (26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_481e6b35ef8c48fa
  have hBridge2 : q11EdgeS003G009082P04AtanP3 = N3.frac (2096077317891186039718651374723463477666529195058079083584277991849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03f9775443fc9b42
  have hBridge3 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge10 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2096077317891186039718651374723463477666529195058079083584277991849 : Int) * (12797813180065667891449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P04AtanP3 * (q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P04AtanP3 * (q11EdgeS003G009082P04AtanDown ^ 2)) = q11EdgeS003G009082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04AtanDown ^ 2) 3 q11EdgeS003G009082P04AtanP3 q11EdgeS003G009082P04AtanP4 q11EdgeS003G009082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f79b7060f4c6d1bf : q11EdgeS003G009082P04AtanP5 = N3.frac (343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanP5_exact : (q11EdgeS003G009082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P04AtanP5 = N3.frac (343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f79b7060f4c6d1bf
  have hBridge2 : q11EdgeS003G009082P04AtanP4 = N3.frac (26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_481e6b35ef8c48fa
  have hBridge3 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge10 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26825205925344515482723349525711168350705357999413797036378857809380334534831779838799201 : Int) * (12797813180065667891449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P04AtanP4 * (q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P04AtanP4 * (q11EdgeS003G009082P04AtanDown ^ 2)) = q11EdgeS003G009082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04AtanDown ^ 2) 4 q11EdgeS003G009082P04AtanP4 q11EdgeS003G009082P04AtanP5 q11EdgeS003G009082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_88c54e0c3aee9c77 : q11EdgeS003G009082P04AtanP6 = N3.frac (4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanP6_exact : (q11EdgeS003G009082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P04AtanP6 = N3.frac (4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88c54e0c3aee9c77
  have hBridge2 : q11EdgeS003G009082P04AtanP5 = N3.frac (343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f79b7060f4c6d1bf
  have hBridge3 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-113127420107 : Int) * (-113127420107 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12797813180065667891449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P04AtanDown ^ 2) = (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanDown) := pow_two q11EdgeS003G009082P04AtanDown
  have hBridge10 : (q11EdgeS003G009082P04AtanDown ^ 2) = N3.frac (12797813180065667891449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (343303973949349690996313540094540115943407979539297407797702474975651417681344314846031329159198912649775932249 : Int) * (12797813180065667891449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P04AtanP5 * (q11EdgeS003G009082P04AtanDown ^ 2)) = N3.frac (4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P04AtanP5 * (q11EdgeS003G009082P04AtanDown ^ 2)) = q11EdgeS003G009082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P04AtanDown ^ 2) 5 q11EdgeS003G009082P04AtanP5 q11EdgeS003G009082P04AtanP6 q11EdgeS003G009082P04AtanP5_exact hBridge19
def q11EdgeS003G009082P04AtanSeries : QI := ⟨((-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791 : Rat) / (3465 * 2 ^ 520)), ((-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G009082P04AtanShifted : QI := ⟨((161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473 : Rat) / (330448150634765625 * 2 ^ 520)), ((161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G009082P04AtanPositive : QI := ⟨((1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529 : Rat) / (330448150634765625 * 2 ^ 520)), ((1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G009082P04AtanValue : QI := ⟨((1570482681303 : Rat) / 1099511627776), ((1570482681305 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_13f5847960f6bac0 : q11EdgeS003G009082P04AtanSeries.lo = N3.frac (-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e181ca025e7a966e : q11EdgeS003G009082P04AtanSeries.hi = N3.frac (-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanSeries_exact : atser q11EdgeS003G009082P04AtanRatio = q11EdgeS003G009082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P04AtanRatio q11EdgeS003G009082P04AtanDown q11EdgeS003G009082P04AtanUp q11EdgeS003G009082P04AtanH0 q11EdgeS003G009082P04AtanP6 q11EdgeS003G009082P04AtanSeries
    q11EdgeS003G009082P04AtanDown_exact q11EdgeS003G009082P04AtanUp_exact q11EdgeS003G009082P04AtanH0_exact q11EdgeS003G009082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P04AtanDown = N3.frac (-113127420107) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P04AtanUp = N3.frac (-56563710053) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082P04AtanH0 = N3.frac (8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1910ff3804d475a2
  have hBridge7 : q11EdgeS003G009082P04AtanP6 = N3.frac (4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88c54e0c3aee9c77
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-113127420107 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113127420106 rfl
  have hBridge11 : q11EdgeS003G009082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-113127420107 : Int) * (8916121827497211515910646624475191936831300101902866912698315604873095846584501321648714903907177192451643280192621570507133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1008657859704469631531462035361026506637373493014957535340532442383752530258241702089250904810979369982965838640854212288430555931123231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanH0) = N3.frac (-1008657859704469631531462035361026506637373493014957535340532442383752530258241702089250904810979369982965838640854212288430555931123231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G009082P04AtanDown) = N3.frac (113127420107) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-113127420107) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (113127420107 : Int) * (4393540122577908175956864974166851552069371944196538282880778503166998504566293028868970892746216627022650612418723560693100110438801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (497029859203831294058742340643247117844456825138761146902562235922987669804311789308525549240456087300019924435773771643227248289818336840371707 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G009082P04AtanDown) * q11EdgeS003G009082P04AtanP6) = N3.frac (497029859203831294058742340643247117844456825138761146902562235922987669804311789308525549240456087300019924435773771643227248289818336840371707) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (497029859203831294058742340643247117844456825138761146902562235922987669804311789308525549240456087300019924435773771643227248289818336840371707 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38233066092602407235287872357172855218804371164520088223274018147922128446485522254501965326188929792309224956597982434094403714601410526182439 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G009082P04AtanDown) * q11EdgeS003G009082P04AtanP6) / (13 : Rat)) = N3.frac (38233066092602407235287872357172855218804371164520088223274018147922128446485522254501965326188929792309224956597982434094403714601410526182439) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-1008657859704469631531462035361026506637373493014957535340532442383752530258241702089250904810979369982965838640854212288430555931123231 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (38233066092602407235287872357172855218804371164520088223274018147922128446485522254501965326188929792309224956597982434094403714601410526182439 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanH0) - (((-q11EdgeS003G009082P04AtanDown) * q11EdgeS003G009082P04AtanP6) / (13 : Rat))) = N3.frac (-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-1008657859704469631531462035361026506637373493014957535340532442383752530258241702089250904810979369982965838640854212288430555931123231 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (38233066092602407235287872357172855218804371164520088223274018147922128446485522254501965326188929792309224956597982434094403714601410526182439 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1219392529753831117556846124496096070062246329958407802408121548093912611722048827748956519715606875856209471145655029037052553265826909083031903739484850623521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanH0) + (((-q11EdgeS003G009082P04AtanDown) * q11EdgeS003G009082P04AtanP6) / (13 : Rat))) = N3.frac (-1219392529753831117556846124496096070062246329958407802408121548093912611722048827748956519715606875856209471145655029037052553265826909083031903739484850623521) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-56563710053 : Int) * 1099511627776 - (-113127420107 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G009082P04AtanUp - q11EdgeS003G009082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1219392529753831117556846124496096070062246329958407802408121548093912611722048827748956519715606875856209471145655029037052553265826909083031903739484850623521 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanH0) + (((-q11EdgeS003G009082P04AtanDown) * q11EdgeS003G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P04AtanUp - q11EdgeS003G009082P04AtanDown)) = N3.frac (-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G009082P04AtanSeries.lo = N3.frac (-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13f5847960f6bac0
  have hBridge53 : q11EdgeS003G009082P04AtanSeries.hi = N3.frac (-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e181ca025e7a966e
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanH0) - (((-q11EdgeS003G009082P04AtanDown) * q11EdgeS003G009082P04AtanP6) / (13 : Rat))) = q11EdgeS003G009082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G009082P04AtanDown * q11EdgeS003G009082P04AtanH0) + (((-q11EdgeS003G009082P04AtanDown) * q11EdgeS003G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P04AtanUp - q11EdgeS003G009082P04AtanDown)) = q11EdgeS003G009082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6223fbea3c0f3f4e : q11EdgeS003G009082P04AtanShifted.lo = N3.frac (161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1831e1d8b3664938 : q11EdgeS003G009082P04AtanShifted.hi = N3.frac (161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanShifted_exact : atanS q11EdgeS003G009082P04AtanReduced = q11EdgeS003G009082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P04AtanReduced q11EdgeS003G009082P04AtanRatio q11EdgeS003G009082P04AtanIndex q11EdgeS003G009082P04AtanSeries q11EdgeS003G009082P04AtanShifted
    q11EdgeS003G009082P04AtanIndex_exact q11EdgeS003G009082P04AtanRatio_exact q11EdgeS003G009082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G009082P04AtanSeries.lo = N3.frac (-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13f5847960f6bac0
  have hBridge9 : q11EdgeS003G009082P04AtanSeries.hi = N3.frac (-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e181ca025e7a966e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1219392529754096072704867859178236615017681537845074116700291672305299900667813928099090664384830574475919960429115731966001777284095183300774091514431294925791 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G009082P04AtanSeries.lo) = N3.frac (161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1219392529743014258830001211414358835661013008708988909843787423056185632856946914673946031841890015209094471465586228720716879317494181847303169830898555163681 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G009082P04AtanSeries.hi) = N3.frac (161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G009082P04AtanShifted.lo = N3.frac (161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6223fbea3c0f3f4e
  have hBridge21 : q11EdgeS003G009082P04AtanShifted.hi = N3.frac (161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1831e1d8b3664938
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G009082P04AtanSeries.lo) = q11EdgeS003G009082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G009082P04AtanSeries.hi) = q11EdgeS003G009082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G009082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_94dd6b086c240e82 : q11EdgeS003G009082P04AtanPositive.lo = N3.frac (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_590c1441880d313f : q11EdgeS003G009082P04AtanPositive.hi = N3.frac (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P04AtanPositive_exact : atanP q11EdgeS003G009082P04AtanMagnitude = q11EdgeS003G009082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P04AtanMagnitude q11EdgeS003G009082P04AtanReduced q11EdgeS003G009082P04AtanShifted q11EdgeS003G009082P04AtanPositive
    q11EdgeS003G009082P04AtanReduced_exact q11EdgeS003G009082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P04AtanMagnitude = N3.frac (8234118876025109843371) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (1 : Int) * 1180954454150000000000 < (8234118876025109843371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7053164421875109843370 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P04AtanShifted.lo = N3.frac (161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6223fbea3c0f3f4e
  have hBridge24 : q11EdgeS003G009082P04AtanShifted.hi = N3.frac (161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1831e1d8b3664938
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (161571777539144298665257926523571229776941993130340976600984137432561496681049750579510879208722347236247141463420963756846620934572504803404237638937612728356318391715663791 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P04AtanShifted.hi) = N3.frac (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (161571777538087454535823992153889838822058339927816578335685022960733911360155620892085023603271389223911349101358371891470984863789606603696295689860792551953218472584507473 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P04AtanShifted.lo) = N3.frac (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P04AtanPositive.lo = N3.frac (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94dd6b086c240e82
  have hBridge46 : q11EdgeS003G009082P04AtanPositive.hi = N3.frac (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_590c1441880d313f
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P04AtanShifted.hi) = q11EdgeS003G009082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P04AtanShifted.lo) = q11EdgeS003G009082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P04AtanValue_exact : atanI q11EdgeS003G009082P04AtanArgument = q11EdgeS003G009082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P04AtanArgument q11EdgeS003G009082P04AtanMagnitude q11EdgeS003G009082P04AtanPositive q11EdgeS003G009082P04AtanValue
    q11EdgeS003G009082P04AtanMagnitude_exact q11EdgeS003G009082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P04AtanArgument = N3.frac (8234118876025109843371) (1180954454150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1180954454150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1180954454149999999999 rfl
  have hInt7 : (0 : Int) * 1180954454150000000000 ≤ (8234118876025109843371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8234118876025109843371 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P04AtanPositive.lo = N3.frac (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94dd6b086c240e82
  have hBridge10 : q11EdgeS003G009082P04AtanPositive.hi = N3.frac (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_590c1441880d313f
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1570482681303 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 337064001111054151437444598255323803868980380868529775087424677638673121031701540691892555923899289315375458511114045895965322379284646770658692864323238651765938243453845504 rfl
  have hInt13 : (1620072297727047772871124275619920959217629761787499527851922195388409053640850376544228039845115141339651075921029274274709472562329964074065283282494306051911752356910952529 : Int) * 1099511627776 < ((1570482681303 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 797165844524959006522125631695439302374086088085392174468535781406637239422518192575160531067026501137406777539085518708728457013864641922319641945395545348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P04AtanPositive.lo) = N3.frac (1570482681303) 1099511627776 := root129_rdn_cert (1570482681303 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1570482681305 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 364846570769950324975083266179935578679761297341948079948427501866837820601937270294438519877120437720774281167406733307216657890681195054964110050582113508716702187957256191 rfl
  have hInt17 : (1620072297728104617006229359217782415962311266139777741648436642205006248709524308526880447252837198018322133718046495092349019813363860096796694128536872671779743950090702767 : Int) * 1099511627776 ≤ (1570482681305 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 769383274866062832984486963770827527563305171611973869607532957178472539852282462972614567113805352732007954882792831297477121502468093638014224759136670491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G009082P04AtanPositive.hi) = N3.frac (1570482681305) 1099511627776 := root129_rup_cert (1570482681305 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P04AtanValue.lo = N3.frac (1570482681303) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G009082P04AtanValue.hi = N3.frac (1570482681305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1570482681303 : Int) * 1099511627776 = (1570482681303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P04AtanPositive.lo) = q11EdgeS003G009082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1570482681305 : Int) * 1099511627776 = (1570482681305 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P04AtanPositive.hi) = q11EdgeS003G009082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P04 : EV := ⟨⟨((-265786911253 : Rat) / 549755813888), ((-531573820677 : Rat) / 1099511627776)⟩, ⟨((1096097294285 : Rat) / 2199023255552), ((1096097296529 : Rat) / 2199023255552)⟩, ⟨((1570482681303 : Rat) / 1099511627776), ((1570482681305 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G009082P04AtU_exact : edge q11EdgeS003G009082P04U q11EdgeS003G009082Y = q11EdgeS003G009082P04 := by
  refine q11Edge082_exact q11EdgeS003G009082P04U q11EdgeS003G009082Y q11EdgeS003G009082P04LogArgument q11EdgeS003G009082P04AtanArgument q11EdgeS003G009082P04LogValue q11EdgeS003G009082P04AtanValue q11EdgeS003G009082P04
    q11EdgeS003G009082P04LogArgument_exact q11EdgeS003G009082P04AtanArgument_exact q11EdgeS003G009082P04LogValue_exact q11EdgeS003G009082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P04U = N3.frac (8234118876025109843371) (5053189428987880645000) := rfl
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
  have hInt18 : (0 : Int) * 5053189428987880645000 ≤ (8234118876025109843371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8234118876025109843371 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P04LogValue.lo = N3.frac (1096097294285) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G009082P04LogValue.hi = N3.frac (1096097296529) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1096097294285 : Int) * (2199023255552 : Int) = (1096097294285 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.lo) = N3.frac (1096097294285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1096097296529 : Int) * (2199023255552 : Int) = (1096097296529 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.hi) = N3.frac (1096097296529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P04AtanValue.lo = N3.frac (1570482681303) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G009082P04AtanValue.hi = N3.frac (1570482681305) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1096097294285 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1102925961267 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1102925961267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8234118876025109843371 : Int) * (-1102925961267 : Int) * (11112081069053881216320709591040000 : Int) = (-9081623476526743874029223982711057 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9081623476526743874029223982711057) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (1570482681303 : Int) * (8681313335198344700250554368 : Int) = (2897919558828457462121015625 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P04AtanValue.lo) = N3.frac (2897919558828457462121015625) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9081623476526743874029223982711057 : Int) * 8681313335198344700250554368 + (2897919558828457462121015625 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (-5372286441226318322514323982711057 : Int) * 11112081069053881216320709591040000 * 8681313335198344700250554368 := rfl
  have hBridge57 : ((q11EdgeS003G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P04AtanValue.lo)) = N3.frac (-5372286441226318322514323982711057) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1096097296529 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1102925959023 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1102925959023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8234118876025109843371 : Int) * (-1102925959023 : Int) * (11112081069053881216320709591040000 : Int) = (-9081623458049381116228877494186533 : Int) * 5053189428987880645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9081623458049381116228877494186533) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (1570482681305 : Int) * (8681313335198344700250554368 : Int) = (2897919558832147944790234375 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P04AtanValue.hi) = N3.frac (2897919558832147944790234375) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11112081069053881216320709591040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9081623458049381116228877494186533 : Int) * 8681313335198344700250554368 + (2897919558832147944790234375 : Int) * 11112081069053881216320709591040000) * (11112081069053881216320709591040000 : Int) = (-5372286422744231746897377494186533 : Int) * 11112081069053881216320709591040000 * 8681313335198344700250554368 := rfl
  have hBridge77 : ((q11EdgeS003G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P04AtanValue.hi)) = N3.frac (-5372286422744231746897377494186533) (11112081069053881216320709591040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-531573822506 : Int) * 11112081069053881216320709591040000 ≤ (-5372286441226318322514323982711057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847170635614159212599244402720768 rfl
  have hInt80 : (-5372286441226318322514323982711057 : Int) * 1099511627776 < ((-531573822506 : Int)+1) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9264910433439722003721465188319231 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P04AtanValue.lo))) = N3.frac (-531573822506) 1099511627776 := root129_rdn_cert (-531573822506 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11112081069053881216320709591040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-531573820677 : Int)-1) * 11112081069053881216320709591040000 < (-5372286422744231746897377494186533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10232071858665840826628799717179391 rfl
  have hInt84 : (-5372286422744231746897377494186533 : Int) * 1099511627776 ≤ (-531573820677 : Int) * 11112081069053881216320709591040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 880009210388040389691909873860608 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P04AtanValue.hi))) = N3.frac (-531573820677) 1099511627776 := root129_rup_cert (-531573820677 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P04.g.lo = N3.frac (-265786911253) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-531573822506 : Int) * 549755813888 = (-265786911253 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P04AtanValue.lo))) = q11EdgeS003G009082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P04.g.hi = N3.frac (-531573820677) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-531573820677 : Int) * 1099511627776 = (-531573820677 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P04AtanValue.hi))) = q11EdgeS003G009082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P04.l.lo = N3.frac (1096097294285) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1096097294285 : Int) * 2199023255552 = (1096097294285 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.lo) = q11EdgeS003G009082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P04.l.hi = N3.frac (1096097296529) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1096097296529 : Int) * 2199023255552 = (1096097296529 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P04LogValue.hi) = q11EdgeS003G009082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P04.a.lo = N3.frac (1570482681303) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1570482681303 : Int) * 1099511627776 = (1570482681303 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G009082P04AtanValue.lo = q11EdgeS003G009082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P04.a.hi = N3.frac (1570482681305) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1570482681305 : Int) * 1099511627776 = (1570482681305 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G009082P04AtanValue.hi = q11EdgeS003G009082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P04_exact : edge (q11EdgeS003G009082X - pinnedEdge 4) q11EdgeS003G009082Y = q11EdgeS003G009082P04 := by
  rw [q11EdgeS003G009082P04U_exact]
  exact q11EdgeS003G009082P04AtU_exact

end Li2Lean.P0.Q11Data
end
