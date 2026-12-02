/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G029.Coordinates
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
def q11EdgeS003G029082F04U : Rat := ((35260454862780207355429 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082F04LogArgument : Rat := ((1247690787233964782521720513809061513935774041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082F04AtanArgument : Rat := ((35260454862780207355429 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082F04U_exact : q11EdgeS003G029082X + frequencyEdge 4 = q11EdgeS003G029082F04U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 2 + (9 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (35260454862780207355429 : Int) * 5167468587700631605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G029082X + frequencyEdge 4) = N3.frac (35260454862780207355429) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082F04U = N3.frac (35260454862780207355429) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35260454862780207355429 : Int) * 5167468587700631605000 = (35260454862780207355429 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X + frequencyEdge 4) = q11EdgeS003G029082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082F04LogArgument_exact : q11EdgeS003G029082F04U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082F04LogArgument := by
  have hBridge1 : q11EdgeS003G029082F04U = N3.frac (35260454862780207355429) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35260454862780207355429 : Int) * (35260454862780207355429 : Int) * (26702731604872760189284668915924876025000000 : Int) = (1243299677130160371522818013809061513935774041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082F04U * q11EdgeS003G029082F04U) = N3.frac (1243299677130160371522818013809061513935774041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04U ^ 2) = (q11EdgeS003G029082F04U * q11EdgeS003G029082F04U) := pow_two q11EdgeS003G029082F04U
  have hBridge8 : (q11EdgeS003G029082F04U ^ 2) = N3.frac (1243299677130160371522818013809061513935774041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt10 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419099515810000000 : Int) * (419099515810000000 : Int) * (1068109264194910407571386756636995041 : Int) = (175644404152176439956100000000000000 : Int) * 1033493717540126321 * 1033493717540126321 := rfl
  have hBridge14 : (q11EdgeS003G029082Y * q11EdgeS003G029082Y) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G029082Y ^ 2) = (q11EdgeS003G029082Y * q11EdgeS003G029082Y) := pow_two q11EdgeS003G029082Y
  have hBridge16 : (q11EdgeS003G029082Y ^ 2) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := hBridge15.trans hBridge14
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1243299677130160371522818013809061513935774041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (1247690787233964782521720513809061513935774041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082F04U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (1247690787233964782521720513809061513935774041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082F04LogArgument = N3.frac (1247690787233964782521720513809061513935774041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1247690787233964782521720513809061513935774041 : Int) * 26702731604872760189284668915924876025000000 = (1247690787233964782521720513809061513935774041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082F04U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082F04AtanArgument_exact : q11EdgeS003G029082F04U / q11EdgeS003G029082Y = q11EdgeS003G029082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G029082F04U = N3.frac (35260454862780207355429) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35260454862780207355429 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (35260454862780207355429 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082F04U / q11EdgeS003G029082Y) = N3.frac (35260454862780207355429) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082F04AtanArgument = N3.frac (35260454862780207355429) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35260454862780207355429 : Int) * 2095497579050000000000 = (35260454862780207355429 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082F04U / q11EdgeS003G029082Y) = q11EdgeS003G029082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082F04LogK : Int := 6
def q11EdgeS003G029082F04LogDown : Rat := ((401366512309 : Rat) / 549755813888)
def q11EdgeS003G029082F04LogUp : Rat := ((802733024619 : Rat) / 1099511627776)
def q11EdgeS003G029082F04LogY : Rat := ((-148389301579 : Rat) / 951122326197)
theorem q11EdgeS003G029082F04LogK_exact : logRed q11EdgeS003G029082F04LogArgument = q11EdgeS003G029082F04LogK := by
  have hBridge1 : q11EdgeS003G029082F04LogArgument = N3.frac (1247690787233964782521720513809061513935774041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13338438985578984868542525535082167432956439 : Int) * 1247690787233964782521720513809061513935774041 + (623241385362699913698085925141782682747669220 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082F04LogArgument.num = (1247690787233964782521720513809061513935774041 : Int) ∧ q11EdgeS003G029082F04LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (-13338438985578984868542525535082167432956439) (623241385362699913698085925141782682747669220) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1247690787233964782521720513809061513935774041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1247690787233964782521720513809061513935774041 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1247690787233964782521720513809061513935774041 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (854487411355928326057109405309596032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247690787233964782521720513809061513935774041 : Int) * 1 * (854487411355928326057109405309596032800000000 : Int) = (1247690787233964782521720513809061513935774041 : Int) * 26702731604872760189284668915924876025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082F04LogArgument / pow2z (5 : Int)) = N3.frac (1247690787233964782521720513809061513935774041) (854487411355928326057109405309596032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (854487411355928326057109405309596032800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 854487411355928326057109405309596032799999999 rfl
  have hInt41 : (4 : Int) * 854487411355928326057109405309596032800000000 < (1247690787233964782521720513809061513935774041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325122716278181043336723920188800410607322122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G029082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G029082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1247690787233964782521720513809061513935774041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G029082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G029082F04LogDown_exact : rdn (q11EdgeS003G029082F04LogArgument / pow2z q11EdgeS003G029082F04LogK) = q11EdgeS003G029082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogArgument = N3.frac (1247690787233964782521720513809061513935774041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1708974822711856652114218810619192065600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1247690787233964782521720513809061513935774041 : Int) * 1 * (1708974822711856652114218810619192065600000000 : Int) = (1247690787233964782521720513809061513935774041 : Int) * 26702731604872760189284668915924876025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F04LogArgument / pow2z q11EdgeS003G029082F04LogK) = N3.frac (1247690787233964782521720513809061513935774041) (1708974822711856652114218810619192065600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1708974822711856652114218810619192065600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (802733024618 : Int) * 1708974822711856652114218810619192065600000000 ≤ (1247690787233964782521720513809061513935774041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1236487142624485961717727027882753197635362816 rfl
  have hInt18 : (1247690787233964782521720513809061513935774041 : Int) * 1099511627776 < ((802733024618 : Int)+1) * 1708974822711856652114218810619192065600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472487680087370690396491782736438867964637183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082F04LogArgument / pow2z q11EdgeS003G029082F04LogK)) = N3.frac (802733024618) 1099511627776 := root129_rdn_cert (802733024618 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F04LogDown = N3.frac (401366512309) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (802733024618 : Int) * 549755813888 = (401366512309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082F04LogArgument / pow2z q11EdgeS003G029082F04LogK)) = q11EdgeS003G029082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F04LogUp_exact : rup (q11EdgeS003G029082F04LogArgument / pow2z q11EdgeS003G029082F04LogK) = q11EdgeS003G029082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogArgument = N3.frac (1247690787233964782521720513809061513935774041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1708974822711856652114218810619192065600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1247690787233964782521720513809061513935774041 : Int) * 1 * (1708974822711856652114218810619192065600000000 : Int) = (1247690787233964782521720513809061513935774041 : Int) * 26702731604872760189284668915924876025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F04LogArgument / pow2z q11EdgeS003G029082F04LogK) = N3.frac (1247690787233964782521720513809061513935774041) (1708974822711856652114218810619192065600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1708974822711856652114218810619192065600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((802733024619 : Int)-1) * 1708974822711856652114218810619192065600000000 < (1247690787233964782521720513809061513935774041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1236487142624485961717727027882753197635362815 rfl
  have hInt18 : (1247690787233964782521720513809061513935774041 : Int) * 1099511627776 ≤ (802733024619 : Int) * 1708974822711856652114218810619192065600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472487680087370690396491782736438867964637184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082F04LogArgument / pow2z q11EdgeS003G029082F04LogK)) = N3.frac (802733024619) 1099511627776 := root129_rup_cert (802733024619 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F04LogUp = N3.frac (802733024619) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (802733024619 : Int) * 1099511627776 = (802733024619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082F04LogArgument / pow2z q11EdgeS003G029082F04LogK)) = q11EdgeS003G029082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F04LogY_exact : logCoordinate q11EdgeS003G029082F04LogDown = q11EdgeS003G029082F04LogY := by
  have hBridge1 : q11EdgeS003G029082F04LogDown = N3.frac (401366512309) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((401366512309 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-148389301579 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082F04LogDown - (1 : Rat)) = N3.frac (-148389301579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((401366512309 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (951122326197 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082F04LogDown + (1 : Rat)) = N3.frac (951122326197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-148389301579 : Int) * 549755813888 * (951122326197 : Int) = (-148389301579 : Int) * 549755813888 * (951122326197 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082F04LogDown - (1 : Rat)) / (q11EdgeS003G029082F04LogDown + (1 : Rat))) = N3.frac (-148389301579) (951122326197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082F04LogDown = ((q11EdgeS003G029082F04LogDown - (1 : Rat)) / (q11EdgeS003G029082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082F04LogDown = N3.frac (-148389301579) (951122326197) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt23 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-148389301579 : Int) * 951122326197 = (-148389301579 : Int) * 951122326197 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082F04LogDown = q11EdgeS003G029082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082F04LogH0 : Rat := ((26130239174336077772902396559711076407784007263378172125850795246767767929162235739304018319251945447663102882094093700812 : Rat) / 25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985)
def q11EdgeS003G029082F04LogH1 : Rat := ((9691600125085891440353732803056910605101379784056871693900848400345292349310533814532360890582547 : Rat) / 28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665)
def q11EdgeS003G029082F04LogH2 : Rat := ((6446078499696260553202273669685902902719466568743674970421601549344342112 : Rat) / 31669155127309868149093156725679403757475417914212835440187039578433937185)
def q11EdgeS003G029082F04LogH3 : Rat := ((1019533244330363316695013510376471194423454347535 : Rat) / 7001542358814417075409318702925492692675737871893)
def q11EdgeS003G029082F04LogH4 : Rat := ((125298085638299356843828 : Rat) / 1105663385921590799701211)
def q11EdgeS003G029082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F04LogP1 : Rat := ((22019384823103411893241 : Rat) / 904633679390392472482809)
def q11EdgeS003G029082F04LogP2 : Rat := ((484853307987916873874107837382349687981484081 : Rat) / 818362093887399398424465822419862782260800530481)
def q11EdgeS003G029082F04LogP3 : Rat := ((10676171571340621078492327479401314469371781013018773555569112996521 : Rat) / 740317912066983930758021845535362685239685094098481867432943782353001129)
def q11EdgeS003G029082F04LogP4 : Rat := ((235082730266825776653905922944090831803672752541046891026028602085223826294976295256414561 : Rat) / 669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361)
def q11EdgeS003G029082F04LogP5 : Rat := ((5176377103011056597043359590004201768860389416471250890947344451284442304028638993222267295099289740302569882201 : Rat) / 605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049)
def q11EdgeS003G029082F04LogP6 : Rat := ((113980639420701666190482315073526079593643700766979702032520995786846284643096045677572826023132193613802792285152693207119111758103441 : Rat) / 548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641)
theorem q11EdgeS003G029082F04LogH6_exact : hsum (q11EdgeS003G029082F04LogY ^ 2) 6 0 = q11EdgeS003G029082F04LogH6 := by
  have hBridge1 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt2 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge6 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge8 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082F04LogH5_exact : hsum (q11EdgeS003G029082F04LogY ^ 2) 5 1 = q11EdgeS003G029082F04LogH5 := by
  have hBridge1 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt2 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge6 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge8 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22019384823103411893241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 904633679390392472482809 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH6)) = q11EdgeS003G029082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 5 0 q11EdgeS003G029082F04LogH6 q11EdgeS003G029082F04LogH5 q11EdgeS003G029082F04LogH6_exact hBridge32
theorem q11EdgeS003G029082F04LogH4_exact : hsum (q11EdgeS003G029082F04LogY ^ 2) 4 2 = q11EdgeS003G029082F04LogH4 := by
  have hBridge1 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt2 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge6 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge8 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogH4 = N3.frac (125298085638299356843828) (1105663385921590799701211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9950970473294317197310899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22019384823103411893241 : Int) * (1 : Int) * (9950970473294317197310899 : Int) = (22019384823103411893241 : Int) * 904633679390392472482809 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH5) = N3.frac (22019384823103411893241) (9950970473294317197310899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9950970473294317197310899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1105663385921590799701211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9950970473294317197310899 + (22019384823103411893241 : Int) * 9) * (1105663385921590799701211 : Int) = (125298085638299356843828 : Int) * 9 * 9950970473294317197310899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH5)) = N3.frac (125298085638299356843828) (1105663385921590799701211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1105663385921590799701211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1105663385921590799701211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125298085638299356843828 : Int) * 1105663385921590799701211 = (125298085638299356843828 : Int) * 1105663385921590799701211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH5)) = q11EdgeS003G029082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 4 1 q11EdgeS003G029082F04LogH5 q11EdgeS003G029082F04LogH4 q11EdgeS003G029082F04LogH5_exact hBridge32
theorem q11EdgeS003G029082F04LogH3_exact : hsum (q11EdgeS003G029082F04LogY ^ 2) 3 3 = q11EdgeS003G029082F04LogH3 := by
  have hBridge1 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt2 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge6 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge8 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogH3 = N3.frac (1019533244330363316695013510376471194423454347535) (7001542358814417075409318702925492692675737871893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F04LogH4 = N3.frac (125298085638299356843828) (1105663385921590799701211) := rfl
  have hInt19 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1105663385921590799701211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1000220336973488153629902671846498956096533981699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22019384823103411893241 : Int) * (125298085638299356843828 : Int) * (1000220336973488153629902671846498956096533981699 : Int) = (2758986765267880437872976932853176903845766548 : Int) * 904633679390392472482809 * 1105663385921590799701211 := rfl
  have hBridge23 : ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH4) = N3.frac (2758986765267880437872976932853176903845766548) (1000220336973488153629902671846498956096533981699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1000220336973488153629902671846498956096533981699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7001542358814417075409318702925492692675737871893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1000220336973488153629902671846498956096533981699 + (2758986765267880437872976932853176903845766548 : Int) * 7) * (7001542358814417075409318702925492692675737871893 : Int) = (1019533244330363316695013510376471194423454347535 : Int) * 7 * 1000220336973488153629902671846498956096533981699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH4)) = N3.frac (1019533244330363316695013510376471194423454347535) (7001542358814417075409318702925492692675737871893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7001542358814417075409318702925492692675737871893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7001542358814417075409318702925492692675737871893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1019533244330363316695013510376471194423454347535 : Int) * 7001542358814417075409318702925492692675737871893 = (1019533244330363316695013510376471194423454347535 : Int) * 7001542358814417075409318702925492692675737871893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH4)) = q11EdgeS003G029082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 3 2 q11EdgeS003G029082F04LogH4 q11EdgeS003G029082F04LogH3 q11EdgeS003G029082F04LogH4_exact hBridge32
theorem q11EdgeS003G029082F04LogH2_exact : hsum (q11EdgeS003G029082F04LogY ^ 2) 2 4 = q11EdgeS003G029082F04LogH2 := by
  have hBridge1 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt2 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge6 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge8 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogH2 = N3.frac (6446078499696260553202273669685902902719466568743674970421601549344342112) (31669155127309868149093156725679403757475417914212835440187039578433937185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F04LogH3 = N3.frac (1019533244330363316695013510376471194423454347535) (7001542358814417075409318702925492692675737871893) := rfl
  have hInt19 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7001542358814417075409318702925492692675737871893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6333831025461973629818631345135880751495083582842567088037407915686787437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22019384823103411893241 : Int) * (1019533244330363316695013510376471194423454347535 : Int) * (6333831025461973629818631345135880751495083582842567088037407915686787437 : Int) = (22449494846857384676728464910004430244876597180221576476838726731510935 : Int) * 904633679390392472482809 * 7001542358814417075409318702925492692675737871893 := rfl
  have hBridge23 : ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH3) = N3.frac (22449494846857384676728464910004430244876597180221576476838726731510935) (6333831025461973629818631345135880751495083582842567088037407915686787437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6333831025461973629818631345135880751495083582842567088037407915686787437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31669155127309868149093156725679403757475417914212835440187039578433937185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6333831025461973629818631345135880751495083582842567088037407915686787437 + (22449494846857384676728464910004430244876597180221576476838726731510935 : Int) * 5) * (31669155127309868149093156725679403757475417914212835440187039578433937185 : Int) = (6446078499696260553202273669685902902719466568743674970421601549344342112 : Int) * 5 * 6333831025461973629818631345135880751495083582842567088037407915686787437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH3)) = N3.frac (6446078499696260553202273669685902902719466568743674970421601549344342112) (31669155127309868149093156725679403757475417914212835440187039578433937185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31669155127309868149093156725679403757475417914212835440187039578433937185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31669155127309868149093156725679403757475417914212835440187039578433937185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6446078499696260553202273669685902902719466568743674970421601549344342112 : Int) * 31669155127309868149093156725679403757475417914212835440187039578433937185 = (6446078499696260553202273669685902902719466568743674970421601549344342112 : Int) * 31669155127309868149093156725679403757475417914212835440187039578433937185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH3)) = q11EdgeS003G029082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 2 3 q11EdgeS003G029082F04LogH3 q11EdgeS003G029082F04LogH2 q11EdgeS003G029082F04LogH3_exact hBridge32
theorem q11EdgeS003G029082F04LogH1_exact : hsum (q11EdgeS003G029082F04LogY ^ 2) 1 5 = q11EdgeS003G029082F04LogH1 := by
  have hBridge1 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt2 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge6 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge8 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogH1 = N3.frac (9691600125085891440353732803056910605101379784056871693900848400345292349310533814532360890582547) (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F04LogH2 = N3.frac (6446078499696260553202273669685902902719466568743674970421601549344342112) (31669155127309868149093156725679403757475417914212835440187039578433937185) := rfl
  have hInt19 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31669155127309868149093156725679403757475417914212835440187039578433937185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22019384823103411893241 : Int) * (6446078499696260553202273669685902902719466568743674970421601549344342112 : Int) * (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 : Int) = (141938683084745050916669424038628958678600691479429080306325776570521334794073603476033524464992 : Int) * 904633679390392472482809 * 31669155127309868149093156725679403757475417914212835440187039578433937185 := rfl
  have hBridge23 : ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH2) = N3.frac (141938683084745050916669424038628958678600691479429080306325776570521334794073603476033524464992) (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 + (141938683084745050916669424038628958678600691479429080306325776570521334794073603476033524464992 : Int) * 3) * (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 : Int) = (9691600125085891440353732803056910605101379784056871693900848400345292349310533814532360890582547 : Int) * 3 * 28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH2)) = N3.frac (9691600125085891440353732803056910605101379784056871693900848400345292349310533814532360890582547) (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9691600125085891440353732803056910605101379784056871693900848400345292349310533814532360890582547 : Int) * 28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 = (9691600125085891440353732803056910605101379784056871693900848400345292349310533814532360890582547 : Int) * 28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH2)) = q11EdgeS003G029082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 1 4 q11EdgeS003G029082F04LogH2 q11EdgeS003G029082F04LogH1 q11EdgeS003G029082F04LogH2_exact hBridge32
theorem q11EdgeS003G029082F04LogH0_exact : hsum (q11EdgeS003G029082F04LogY ^ 2) 0 6 = q11EdgeS003G029082F04LogH0 := by
  have hBridge1 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt2 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge6 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge8 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F04LogH0 = N3.frac (26130239174336077772902396559711076407784007263378172125850795246767767929162235739304018319251945447663102882094093700812) (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F04LogH1 = N3.frac (9691600125085891440353732803056910605101379784056871693900848400345292349310533814532360890582547) (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665) := rfl
  have hInt19 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22019384823103411893241 : Int) * (9691600125085891440353732803056910605101379784056871693900848400345292349310533814532360890582547 : Int) * (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 : Int) = (213403072705903406270620438286613761319142629311362922541749327782869067681522215789705999239237240039240787032661864827 : Int) * 904633679390392472482809 * 28648984326003439168311190137054844939268337277732327840783567871324313043549380633168982098352665 := rfl
  have hBridge23 : ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH1) = N3.frac (213403072705903406270620438286613761319142629311362922541749327782869067681522215789705999239237240039240787032661864827) (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 + (213403072705903406270620438286613761319142629311362922541749327782869067681522215789705999239237240039240787032661864827 : Int) * 1) * (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 : Int) = (26130239174336077772902396559711076407784007263378172125850795246767767929162235739304018319251945447663102882094093700812 : Int) * 1 * 25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH1)) = N3.frac (26130239174336077772902396559711076407784007263378172125850795246767767929162235739304018319251945447663102882094093700812) (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26130239174336077772902396559711076407784007263378172125850795246767767929162235739304018319251945447663102882094093700812 : Int) * 25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 = (26130239174336077772902396559711076407784007263378172125850795246767767929162235739304018319251945447663102882094093700812 : Int) * 25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F04LogY ^ 2) * q11EdgeS003G029082F04LogH1)) = q11EdgeS003G029082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 0 5 q11EdgeS003G029082F04LogH1 q11EdgeS003G029082F04LogH0 q11EdgeS003G029082F04LogH1_exact hBridge32
theorem q11EdgeS003G029082F04LogP0_exact : (q11EdgeS003G029082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F04LogP0 := by
  have hBridge1 : q11EdgeS003G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082F04LogP1_exact : (q11EdgeS003G029082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F04LogP1 := by
  have hBridge1 : q11EdgeS003G029082F04LogP1 = N3.frac (22019384823103411893241) (904633679390392472482809) := rfl
  have hBridge2 : q11EdgeS003G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt4 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge8 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge10 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22019384823103411893241 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 1 * 904633679390392472482809 := rfl
  have hBridge15 : (q11EdgeS003G029082F04LogP0 * (q11EdgeS003G029082F04LogY ^ 2)) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22019384823103411893241 : Int) * 904633679390392472482809 = (22019384823103411893241 : Int) * 904633679390392472482809 := rfl
  have hBridge19 : (q11EdgeS003G029082F04LogP0 * (q11EdgeS003G029082F04LogY ^ 2)) = q11EdgeS003G029082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 0 q11EdgeS003G029082F04LogP0 q11EdgeS003G029082F04LogP1 q11EdgeS003G029082F04LogP0_exact hBridge19
theorem q11EdgeS003G029082F04LogP2_exact : (q11EdgeS003G029082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F04LogP2 := by
  have hBridge1 : q11EdgeS003G029082F04LogP2 = N3.frac (484853307987916873874107837382349687981484081) (818362093887399398424465822419862782260800530481) := rfl
  have hBridge2 : q11EdgeS003G029082F04LogP1 = N3.frac (22019384823103411893241) (904633679390392472482809) := rfl
  have hBridge3 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt4 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge8 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge10 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge9.trans hBridge8
  have hInt11 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (818362093887399398424465822419862782260800530481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22019384823103411893241 : Int) * (22019384823103411893241 : Int) * (818362093887399398424465822419862782260800530481 : Int) = (484853307987916873874107837382349687981484081 : Int) * 904633679390392472482809 * 904633679390392472482809 := rfl
  have hBridge15 : (q11EdgeS003G029082F04LogP1 * (q11EdgeS003G029082F04LogY ^ 2)) = N3.frac (484853307987916873874107837382349687981484081) (818362093887399398424465822419862782260800530481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (818362093887399398424465822419862782260800530481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (818362093887399398424465822419862782260800530481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (484853307987916873874107837382349687981484081 : Int) * 818362093887399398424465822419862782260800530481 = (484853307987916873874107837382349687981484081 : Int) * 818362093887399398424465822419862782260800530481 := rfl
  have hBridge19 : (q11EdgeS003G029082F04LogP1 * (q11EdgeS003G029082F04LogY ^ 2)) = q11EdgeS003G029082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 1 q11EdgeS003G029082F04LogP1 q11EdgeS003G029082F04LogP2 q11EdgeS003G029082F04LogP1_exact hBridge19
theorem q11EdgeS003G029082F04LogP3_exact : (q11EdgeS003G029082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F04LogP3 := by
  have hBridge1 : q11EdgeS003G029082F04LogP3 = N3.frac (10676171571340621078492327479401314469371781013018773555569112996521) (740317912066983930758021845535362685239685094098481867432943782353001129) := rfl
  have hBridge2 : q11EdgeS003G029082F04LogP2 = N3.frac (484853307987916873874107837382349687981484081) (818362093887399398424465822419862782260800530481) := rfl
  have hBridge3 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt4 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge8 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge10 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge9.trans hBridge8
  have hInt11 : (818362093887399398424465822419862782260800530481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (740317912066983930758021845535362685239685094098481867432943782353001129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (484853307987916873874107837382349687981484081 : Int) * (22019384823103411893241 : Int) * (740317912066983930758021845535362685239685094098481867432943782353001129 : Int) = (10676171571340621078492327479401314469371781013018773555569112996521 : Int) * 818362093887399398424465822419862782260800530481 * 904633679390392472482809 := rfl
  have hBridge15 : (q11EdgeS003G029082F04LogP2 * (q11EdgeS003G029082F04LogY ^ 2)) = N3.frac (10676171571340621078492327479401314469371781013018773555569112996521) (740317912066983930758021845535362685239685094098481867432943782353001129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (740317912066983930758021845535362685239685094098481867432943782353001129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (740317912066983930758021845535362685239685094098481867432943782353001129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10676171571340621078492327479401314469371781013018773555569112996521 : Int) * 740317912066983930758021845535362685239685094098481867432943782353001129 = (10676171571340621078492327479401314469371781013018773555569112996521 : Int) * 740317912066983930758021845535362685239685094098481867432943782353001129 := rfl
  have hBridge19 : (q11EdgeS003G029082F04LogP2 * (q11EdgeS003G029082F04LogY ^ 2)) = q11EdgeS003G029082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 2 q11EdgeS003G029082F04LogP2 q11EdgeS003G029082F04LogP3 q11EdgeS003G029082F04LogP2_exact hBridge19
theorem q11EdgeS003G029082F04LogP4_exact : (q11EdgeS003G029082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F04LogP4 := by
  have hBridge1 : q11EdgeS003G029082F04LogP4 = N3.frac (235082730266825776653905922944090831803672752541046891026028602085223826294976295256414561) (669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361) := rfl
  have hBridge2 : q11EdgeS003G029082F04LogP3 = N3.frac (10676171571340621078492327479401314469371781013018773555569112996521) (740317912066983930758021845535362685239685094098481867432943782353001129) := rfl
  have hBridge3 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt4 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge8 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge10 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge9.trans hBridge8
  have hInt11 : (740317912066983930758021845535362685239685094098481867432943782353001129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10676171571340621078492327479401314469371781013018773555569112996521 : Int) * (22019384823103411893241 : Int) * (669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361 : Int) = (235082730266825776653905922944090831803672752541046891026028602085223826294976295256414561 : Int) * 740317912066983930758021845535362685239685094098481867432943782353001129 * 904633679390392472482809 := rfl
  have hBridge15 : (q11EdgeS003G029082F04LogP3 * (q11EdgeS003G029082F04LogY ^ 2)) = N3.frac (235082730266825776653905922944090831803672752541046891026028602085223826294976295256414561) (669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235082730266825776653905922944090831803672752541046891026028602085223826294976295256414561 : Int) * 669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361 = (235082730266825776653905922944090831803672752541046891026028602085223826294976295256414561 : Int) * 669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361 := rfl
  have hBridge19 : (q11EdgeS003G029082F04LogP3 * (q11EdgeS003G029082F04LogY ^ 2)) = q11EdgeS003G029082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 3 q11EdgeS003G029082F04LogP3 q11EdgeS003G029082F04LogP4 q11EdgeS003G029082F04LogP3_exact hBridge19
theorem q11EdgeS003G029082F04LogP5_exact : (q11EdgeS003G029082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F04LogP5 := by
  have hBridge1 : q11EdgeS003G029082F04LogP5 = N3.frac (5176377103011056597043359590004201768860389416471250890947344451284442304028638993222267295099289740302569882201) (605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049) := rfl
  have hBridge2 : q11EdgeS003G029082F04LogP4 = N3.frac (235082730266825776653905922944090831803672752541046891026028602085223826294976295256414561) (669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361) := rfl
  have hBridge3 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt4 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge8 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge10 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge9.trans hBridge8
  have hInt11 : (669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235082730266825776653905922944090831803672752541046891026028602085223826294976295256414561 : Int) * (22019384823103411893241 : Int) * (605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049 : Int) = (5176377103011056597043359590004201768860389416471250890947344451284442304028638993222267295099289740302569882201 : Int) * 669716516711768707830651198009074297281597494804132339135200287901087837381673832983171010091361 * 904633679390392472482809 := rfl
  have hBridge15 : (q11EdgeS003G029082F04LogP4 * (q11EdgeS003G029082F04LogY ^ 2)) = N3.frac (5176377103011056597043359590004201768860389416471250890947344451284442304028638993222267295099289740302569882201) (605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5176377103011056597043359590004201768860389416471250890947344451284442304028638993222267295099289740302569882201 : Int) * 605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049 = (5176377103011056597043359590004201768860389416471250890947344451284442304028638993222267295099289740302569882201 : Int) * 605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049 := rfl
  have hBridge19 : (q11EdgeS003G029082F04LogP4 * (q11EdgeS003G029082F04LogY ^ 2)) = q11EdgeS003G029082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 4 q11EdgeS003G029082F04LogP4 q11EdgeS003G029082F04LogP5 q11EdgeS003G029082F04LogP4_exact hBridge19
theorem q11EdgeS003G029082F04LogP6_exact : (q11EdgeS003G029082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F04LogP6 := by
  have hBridge1 : q11EdgeS003G029082F04LogP6 = N3.frac (113980639420701666190482315073526079593643700766979702032520995786846284643096045677572826023132193613802792285152693207119111758103441) (548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641) := rfl
  have hBridge2 : q11EdgeS003G029082F04LogP5 = N3.frac (5176377103011056597043359590004201768860389416471250890947344451284442304028638993222267295099289740302569882201) (605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049) := rfl
  have hBridge3 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hInt4 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge8 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge10 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge9.trans hBridge8
  have hInt11 : (605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5176377103011056597043359590004201768860389416471250890947344451284442304028638993222267295099289740302569882201 : Int) * (22019384823103411893241 : Int) * (548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641 : Int) = (113980639420701666190482315073526079593643700766979702032520995786846284643096045677572826023132193613802792285152693207119111758103441 : Int) * 605848116661484595583599961280052373553724108328834500856575099404841791567081614835399508779517854204194178845591913049 * 904633679390392472482809 := rfl
  have hBridge15 : (q11EdgeS003G029082F04LogP5 * (q11EdgeS003G029082F04LogY ^ 2)) = N3.frac (113980639420701666190482315073526079593643700766979702032520995786846284643096045677572826023132193613802792285152693207119111758103441) (548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113980639420701666190482315073526079593643700766979702032520995786846284643096045677572826023132193613802792285152693207119111758103441 : Int) * 548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641 = (113980639420701666190482315073526079593643700766979702032520995786846284643096045677572826023132193613802792285152693207119111758103441 : Int) * 548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641 := rfl
  have hBridge19 : (q11EdgeS003G029082F04LogP5 * (q11EdgeS003G029082F04LogY ^ 2)) = q11EdgeS003G029082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04LogY ^ 2) 5 q11EdgeS003G029082F04LogP5 q11EdgeS003G029082F04LogP6 q11EdgeS003G029082F04LogP5_exact hBridge19
def q11EdgeS003G029082F04LogPositive : QI := ⟨((264177176937 : Rat) / 68719476736), ((1056708707785 : Rat) / 274877906944)⟩
theorem q11EdgeS003G029082F04LogPositive_exact : logPos q11EdgeS003G029082F04LogArgument q11EdgeS003G029082F04LogK = q11EdgeS003G029082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082F04LogArgument q11EdgeS003G029082F04LogK q11EdgeS003G029082F04LogDown q11EdgeS003G029082F04LogUp q11EdgeS003G029082F04LogY q11EdgeS003G029082F04LogH0 q11EdgeS003G029082F04LogP6 q11EdgeS003G029082F04LogPositive
    q11EdgeS003G029082F04LogDown_exact q11EdgeS003G029082F04LogUp_exact q11EdgeS003G029082F04LogY_exact q11EdgeS003G029082F04LogH0_exact q11EdgeS003G029082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F04LogDown = N3.frac (401366512309) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G029082F04LogUp = N3.frac (802733024619) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082F04LogY = N3.frac (-148389301579) (951122326197) := rfl
  have hBridge7 : q11EdgeS003G029082F04LogH0 = N3.frac (26130239174336077772902396559711076407784007263378172125850795246767767929162235739304018319251945447663102882094093700812) (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985) := rfl
  have hBridge8 : q11EdgeS003G029082F04LogP6 = N3.frac (113980639420701666190482315073526079593643700766979702032520995786846284643096045677572826023132193613802792285152693207119111758103441) (548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (401366512309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401366512308 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (951122326197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951122326196 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-148389301579 : Int) * 1 < (0 : Int) * 951122326197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148389301578 rfl
  have hBridge16 : q11EdgeS003G029082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082F04LogY) = N3.frac (148389301579) (951122326197) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-148389301579) (951122326197))
  have hInt18 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-148389301579 : Int) * (26130239174336077772902396559711076407784007263378172125850795246767767929162235739304018319251945447663102882094093700812 : Int) * (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 : Int) = (-3877447941171956201743212397230818998181373036898550065908645197829602040217139307937475997942017634715736334361964549224476065182148 : Int) * 951122326197 * 25916836101630174366631776121424462646464864634066809203309045918984898861480713523514312320012708207623862095061431835985 := rfl
  have hBridge22 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0) = N3.frac (-3877447941171956201743212397230818998181373036898550065908645197829602040217139307937475997942017634715736334361964549224476065182148) (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3877447941171956201743212397230818998181373036898550065908645197829602040217139307937475997942017634715736334361964549224476065182148 : Int) * (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 : Int) = (-7754895882343912403486424794461637996362746073797100131817290395659204080434278615874951995884035269431472668723929098448952130364296 : Int) * 1 * 24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) = N3.frac (-7754895882343912403486424794461637996362746073797100131817290395659204080434278615874951995884035269431472668723929098448952130364296) (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521282194385307035782004084452760401021517823131576212305893610778975554432132361430202252652616920682292808458423056652317977691191240723658571592564070277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148389301579 : Int) * (113980639420701666190482315073526079593643700766979702032520995786846284643096045677572826023132193613802792285152693207119111758103441 : Int) * (521282194385307035782004084452760401021517823131576212305893610778975554432132361430202252652616920682292808458423056652317977691191240723658571592564070277 : Int) = (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339 : Int) * 951122326197 * 548070610927218551517149466854047915652933988375274682171601656200813467352644299469142443048062631012011876744712979152178497803669553075274641 := rfl
  have hBridge32 : ((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) = N3.frac (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339) (521282194385307035782004084452760401021517823131576212305893610778975554432132361430202252652616920682292808458423056652317977691191240723658571592564070277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (951122326197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-148389301579 : Int) * (-148389301579 : Int) * (904633679390392472482809 : Int) = (22019384823103411893241 : Int) * 951122326197 * 951122326197 := rfl
  have hBridge37 : (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) = N3.frac (22019384823103411893241) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082F04LogY ^ 2) = (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogY) := pow_two q11EdgeS003G029082F04LogY
  have hBridge39 : (q11EdgeS003G029082F04LogY ^ 2) = N3.frac (22019384823103411893241) (904633679390392472482809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 904633679390392472482809 - (22019384823103411893241 : Int) * 1) * (904633679390392472482809 : Int) = (882614294567289060589568 : Int) * 1 * 904633679390392472482809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2)) = N3.frac (882614294567289060589568) (904633679390392472482809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (521282194385307035782004084452760401021517823131576212305893610778975554432132361430202252652616920682292808458423056652317977691191240723658571592564070277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (904633679390392472482809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (508593839417872273639955647640484807043639043260950546945403962936758700451065031348076449696442155034128197093564876540852397974395051115560259659344379904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (882614294567289060589568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339 : Int) * 904633679390392472482809 * (508593839417872273639955647640484807043639043260950546945403962936758700451065031348076449696442155034128197093564876540852397974395051115560259659344379904 : Int) = (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339 : Int) * 521282194385307035782004084452760401021517823131576212305893610778975554432132361430202252652616920682292808458423056652317977691191240723658571592564070277 * (882614294567289060589568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))) = N3.frac (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339) (508593839417872273639955647640484807043639043260950546945403962936758700451065031348076449696442155034128197093564876540852397974395051115560259659344379904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (508593839417872273639955647640484807043639043260950546945403962936758700451065031348076449696442155034128197093564876540852397974395051115560259659344379904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339 : Int) * (254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952 : Int) = (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339 : Int) * 1 * 508593839417872273639955647640484807043639043260950546945403962936758700451065031348076449696442155034128197093564876540852397974395051115560259659344379904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2)))) = N3.frac (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339) (254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G029082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G029082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G029082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((802733024619 : Int) * 549755813888 - (401366512309 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G029082F04LogUp - q11EdgeS003G029082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (802733024618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (401366512309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (802733024618 : Int) = (1 : Int) * 1099511627776 * (401366512309 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082F04LogUp - q11EdgeS003G029082F04LogDown) / q11EdgeS003G029082F04LogDown) = N3.frac (1) (802733024618) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7754895882343912403486424794461637996362746073797100131817290395659204080434278615874951995884035269431472668723929098448952130364296 : Int) * 254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952 - (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339 : Int) * 24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045) * (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) = (-4400088402911651639914988668710692407312650037575414019651086558663699672294213863161352980114374426222381619514722807268901248551450740446530809697135932013 : Int) * 24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 * 254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) = N3.frac (-4400088402911651639914988668710692407312650037575414019651086558663699672294213863161352980114374426222381619514722807268901248551450740446530809697135932013) (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4400088402911651639914988668710692407312650037575414019651086558663699672294213863161352980114374426222381619514722807268901248551450740446530809697135932013 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360) * (1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 : Int) = (5127661253082899659253958399435996084299103840103304511846254070056327749556358715274721875769823064967137544368781918140248083458705451386964624637334191378165170594822947 : Int) * 13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) + ((q11EdgeS003G029082F04LogK : Rat) * L2.lo)) = N3.frac (5127661253082899659253958399435996084299103840103304511846254070056327749556358715274721875769823064967137544368781918140248083458705451386964624637334191378165170594822947) (1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7754895882343912403486424794461637996362746073797100131817290395659204080434278615874951995884035269431472668723929098448952130364296 : Int) * 254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952 + (16913507477165755400127268310911558983742752884584984609875317309463721733220055502311713477481862308342400401433817556375262584447816403626633339 : Int) * 24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045) * (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) = (-4400088401051165817426755574696692893112378549363711202346738251577414768253204472507146874860085943699376765597058763111181317350171856157271005298206264723 : Int) * 24650081440648880547397536040346953241526396869382340741760668064357606610046313126336288992233262907037002165859962993459605772799045 * 254296919708936136819977823820242403521819521630475273472701981468379350225532515674038224848221077517064098546782438270426198987197525557780129829672189952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) = N3.frac (-4400088401051165817426755574696692893112378549363711202346738251577414768253204472507146874860085943699376765597058763111181317350171856157271005298206264723) (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (802733024618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4400088401051165817426755574696692893112378549363711202346738251577414768253204472507146874860085943699376765597058763111181317350171856157271005298206264723 : Int) * 802733024618 + (1 : Int) * 13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360) * (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) = (-4400088401033742427389143477549616377330189868111315799867699615054404682636569082468274352632759609570429200619653609957750508135010925081229453903549517203 : Int) * 13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 * 802733024618 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) + ((q11EdgeS003G029082F04LogUp - q11EdgeS003G029082F04LogDown) / q11EdgeS003G029082F04LogDown)) = N3.frac (-4400088401033742427389143477549616377330189868111315799867699615054404682636569082468274352632759609570429200619653609957750508135010925081229453903549517203) (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4400088401033742427389143477549616377330189868111315799867699615054404682636569082468274352632759609570429200619653609957750508135010925081229453903549517203 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360) * (1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 : Int) = (5127661253261991037714819908250333333590814965603485539539581724489325627621814765630408427155324978688640328439272006878859485296710328476898210897115227587659517484680413 : Int) * 13986330583991487525098780310113332193700073689676140040998608980760864262404288362072102366652159263438525420073034104873440944295863905677907140631970447360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) + ((q11EdgeS003G029082F04LogUp - q11EdgeS003G029082F04LogDown) / q11EdgeS003G029082F04LogDown)) + ((q11EdgeS003G029082F04LogK : Rat) * L2.hi)) = N3.frac (5127661253261991037714819908250333333590814965603485539539581724489325627621814765630408427155324978688640328439272006878859485296710328476898210897115227587659517484680413) (1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4226834830992 : Int) * 1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 ≤ (5127661253082899659253958399435996084299103840103304511846254070056327749556358715274721875769823064967137544368781918140248083458705451386964624637334191378165170594822947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168851682788494434885067790362888684091828826445575357793908750609181798644080298733962740861937890312048329908908279406761572550009998726654587359379504902508614487375872 rfl
  have hInt115 : (5127661253082899659253958399435996084299103840103304511846254070056327749556358715274721875769823064967137544368781918140248083458705451386964624637334191378165170594822947 : Int) * 1099511627776 < ((4226834830992 : Int)+1) * 1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1164988743083496486621697604812409262237295022438639047361140476224244129701055233842798730567139187881475593971958162784690543872248750823011544674156495097491385512624127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) + ((q11EdgeS003G029082F04LogK : Rat) * L2.lo))) = N3.frac (4226834830992) 1099511627776 := root129_rdn_cert (4226834830992 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4226834831140 : Int)-1) * 1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 < (5127661253261991037714819908250333333590814965603485539539581724489325627621814765630408427155324978688640328439272006878859485296710328476898210897115227587659517484680413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007362131755332037145875434953693236783686982229281659743191645399118134277900901855103683480243442124432114486850294081281127857661187150887902466713799639694040773951487 rfl
  have hInt119 : (5127661253261991037714819908250333333590814965603485539539581724489325627621814765630408427155324978688640328439272006878859485296710328476898210897115227587659517484680413 : Int) * 1099511627776 ≤ (4226834831140 : Int) * 1333840425871990921506765395175297946329123848884214405155049226833425928345135532576761471429077078193523923880866442191452116422258749549666132033536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326478294116658884360889960221604709545436866654932745411857581434307794067234630721657787948833636069091809394016148110170988564597562398778229566822200360305959226048512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) + ((q11EdgeS003G029082F04LogUp - q11EdgeS003G029082F04LogDown) / q11EdgeS003G029082F04LogDown)) + ((q11EdgeS003G029082F04LogK : Rat) * L2.hi))) = N3.frac (4226834831140) 1099511627776 := root129_rup_cert (4226834831140 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082F04LogPositive.lo = N3.frac (264177176937) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G029082F04LogPositive.hi = N3.frac (1056708707785) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4226834830992 : Int) * 68719476736 = (264177176937 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) + ((q11EdgeS003G029082F04LogK : Rat) * L2.lo))) = q11EdgeS003G029082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4226834831140 : Int) * 274877906944 = (1056708707785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082F04LogY * q11EdgeS003G029082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F04LogY) * q11EdgeS003G029082F04LogP6) / ((1 : Rat) - (q11EdgeS003G029082F04LogY ^ 2))))) + ((q11EdgeS003G029082F04LogUp - q11EdgeS003G029082F04LogDown) / q11EdgeS003G029082F04LogDown)) + ((q11EdgeS003G029082F04LogK : Rat) * L2.hi))) = q11EdgeS003G029082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082F04LogValue : QI := ⟨((264177176937 : Rat) / 68719476736), ((1056708707785 : Rat) / 274877906944)⟩
theorem q11EdgeS003G029082F04LogValue_exact : logI q11EdgeS003G029082F04LogArgument = q11EdgeS003G029082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082F04LogArgument q11EdgeS003G029082F04LogK q11EdgeS003G029082F04LogPositive q11EdgeS003G029082F04LogValue q11EdgeS003G029082F04LogK_exact q11EdgeS003G029082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F04LogArgument = N3.frac (1247690787233964782521720513809061513935774041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (1247690787233964782521720513809061513935774041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247690787233964782521720513809061513935774040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F04LogPositive.lo = N3.frac (264177176937) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G029082F04LogPositive.hi = N3.frac (1056708707785) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G029082F04LogValue.lo = N3.frac (264177176937) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G029082F04LogValue.hi = N3.frac (1056708707785) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (264177176937 : Int) * 68719476736 = (264177176937 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G029082F04LogPositive.lo = q11EdgeS003G029082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1056708707785 : Int) * 274877906944 = (1056708707785 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G029082F04LogPositive.hi = q11EdgeS003G029082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082F04AtanMagnitude : Rat := ((35260454862780207355429 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082F04AtanReduced : Rat := ((2095497579050000000000 : Rat) / 35260454862780207355429)
def q11EdgeS003G029082F04AtanRatio : Rat := ((2095497579050000000000 : Rat) / 35260454862780207355429)
def q11EdgeS003G029082F04AtanDown : Rat := ((65343001475 : Rat) / 1099511627776)
def q11EdgeS003G029082F04AtanUp : Rat := ((16335750369 : Rat) / 274877906944)
def q11EdgeS003G029082F04AtanIndex : Nat := 0
theorem q11EdgeS003G029082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082F04AtanArgument = q11EdgeS003G029082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082F04AtanArgument = N3.frac (35260454862780207355429) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (35260454862780207355429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35260454862780207355429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082F04AtanMagnitude = N3.frac (35260454862780207355429) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35260454862780207355429 : Int) * 2095497579050000000000 = (35260454862780207355429 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082F04AtanArgument = q11EdgeS003G029082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082F04AtanMagnitude = q11EdgeS003G029082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G029082F04AtanMagnitude = N3.frac (35260454862780207355429) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (35260454862780207355429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33164957283730207355428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (35260454862780207355429 : Int) = (2095497579050000000000 : Int) * 1 * (35260454862780207355429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082F04AtanMagnitude) = N3.frac (2095497579050000000000) (35260454862780207355429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082F04AtanReduced = N3.frac (2095497579050000000000) (35260454862780207355429) := rfl
  have hInt14 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 35260454862780207355429 = (2095497579050000000000 : Int) * 35260454862780207355429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082F04AtanMagnitude) = q11EdgeS003G029082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082F04AtanIndex_exact : atIdx q11EdgeS003G029082F04AtanReduced = q11EdgeS003G029082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G029082F04AtanReduced = N3.frac (2095497579050000000000) (35260454862780207355429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35260454862780207355429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35260454862780207355428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2095497579050000000000 : Int) * 8 < (1 : Int) * 35260454862780207355429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18496474230380207355428 rfl
  have hBridge13 : q11EdgeS003G029082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G029082F04AtanIndex]
theorem q11EdgeS003G029082F04AtanRatio_exact : (q11EdgeS003G029082F04AtanReduced - (q11EdgeS003G029082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082F04AtanReduced * ((q11EdgeS003G029082F04AtanIndex : Rat) / 4)) = q11EdgeS003G029082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G029082F04AtanReduced = N3.frac (2095497579050000000000) (35260454862780207355429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G029082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G029082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G029082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 1 - (0 : Int) * 35260454862780207355429) * (35260454862780207355429 : Int) = (2095497579050000000000 : Int) * 35260454862780207355429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G029082F04AtanReduced - ((q11EdgeS003G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2095497579050000000000) (35260454862780207355429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35260454862780207355429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G029082F04AtanReduced * ((q11EdgeS003G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082F04AtanReduced * ((q11EdgeS003G029082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2095497579050000000000 : Int) * 1 * (35260454862780207355429 : Int) = (2095497579050000000000 : Int) * 35260454862780207355429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F04AtanReduced - ((q11EdgeS003G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F04AtanReduced * ((q11EdgeS003G029082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2095497579050000000000) (35260454862780207355429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082F04AtanRatio = N3.frac (2095497579050000000000) (35260454862780207355429) := rfl
  have hInt35 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35260454862780207355429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2095497579050000000000 : Int) * 35260454862780207355429 = (2095497579050000000000 : Int) * 35260454862780207355429 := rfl
  have hBridge38 : ((q11EdgeS003G029082F04AtanReduced - ((q11EdgeS003G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F04AtanReduced * ((q11EdgeS003G029082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082F04AtanDown_exact : rdn q11EdgeS003G029082F04AtanRatio = q11EdgeS003G029082F04AtanDown := by
  have hBridge1 : q11EdgeS003G029082F04AtanRatio = N3.frac (2095497579050000000000) (35260454862780207355429) := rfl
  have hInt2 : 0 < (35260454862780207355429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65343001475 : Int) * 35260454862780207355429 ≤ (2095497579050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34114723866197003742225 rfl
  have hInt4 : (2095497579050000000000 : Int) * 1099511627776 < ((65343001475 : Int)+1) * 35260454862780207355429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145730996583203613203 rfl
  have hBridge5 : (rdn q11EdgeS003G029082F04AtanRatio) = N3.frac (65343001475) 1099511627776 := root129_rdn_cert (65343001475 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65343001475 : Int) * 1099511627776 = (65343001475 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082F04AtanRatio) = q11EdgeS003G029082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082F04AtanUp_exact : rup q11EdgeS003G029082F04AtanRatio = q11EdgeS003G029082F04AtanUp := by
  have hBridge1 : q11EdgeS003G029082F04AtanRatio = N3.frac (2095497579050000000000) (35260454862780207355429) := rfl
  have hInt2 : 0 < (35260454862780207355429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65343001476 : Int)-1) * 35260454862780207355429 < (2095497579050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34114723866197003742224 rfl
  have hInt4 : (2095497579050000000000 : Int) * 1099511627776 ≤ (65343001476 : Int) * 35260454862780207355429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1145730996583203613204 rfl
  have hBridge5 : (rup q11EdgeS003G029082F04AtanRatio) = N3.frac (65343001476) 1099511627776 := root129_rup_cert (65343001476 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F04AtanUp = N3.frac (16335750369) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65343001476 : Int) * 274877906944 = (16335750369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082F04AtanRatio) = q11EdgeS003G029082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082F04AtanH0 : Rat := ((1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G029082F04AtanH1 : Rat := ((492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G029082F04AtanH2 : Rat := ((1221344584891308439710333027809062232569563354208209937047808924538127632893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G029082F04AtanH3 : Rat := ((144292355087264785414890481650001189873084742293999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G029082F04AtanH4 : Rat := ((13259756645185064252187311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G029082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F04AtanP1 : Rat := ((4269707841761852175625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G029082F04AtanP2 : Rat := ((18230405054002653697478361888754545844140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G029082F04AtanP3 : Rat := ((77838503417570032679847921018198194696429925442107962314697265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G029082F04AtanP4 : Rat := ((332347668433005498875842638306894023309238927214136233382021915655909888354644775390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G029082F04AtanP5 : Rat := ((1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G029082F04AtanP6 : Rat := ((6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G029082F04AtanH6_exact : hsum (-q11EdgeS003G029082F04AtanDown ^ 2) 6 0 = q11EdgeS003G029082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge8 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (-4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082F04AtanH5_exact : hsum (-q11EdgeS003G029082F04AtanDown ^ 2) 5 1 = q11EdgeS003G029082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge8 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (-4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4269707841761852175625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH6)) = q11EdgeS003G029082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F04AtanDown ^ 2) 5 0 q11EdgeS003G029082F04AtanH6 q11EdgeS003G029082F04AtanH5 q11EdgeS003G029082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f08ac9445fd32df2 : q11EdgeS003G029082F04AtanH4 = N3.frac (13259756645185064252187311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanH4_exact : hsum (-q11EdgeS003G029082F04AtanDown ^ 2) 4 2 = q11EdgeS003G029082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge8 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (-4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F04AtanH4 = N3.frac (13259756645185064252187311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f08ac9445fd32df2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4269707841761852175625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4269707841761852175625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH5) = N3.frac (-4269707841761852175625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4269707841761852175625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259756645185064252187311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH5)) = N3.frac (13259756645185064252187311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259756645185064252187311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259756645185064252187311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH5)) = q11EdgeS003G029082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F04AtanDown ^ 2) 4 1 q11EdgeS003G029082F04AtanH5 q11EdgeS003G029082F04AtanH4 q11EdgeS003G029082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_662db0c16c0b2438 : q11EdgeS003G029082F04AtanH3 = N3.frac (144292355087264785414890481650001189873084742293999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanH3_exact : hsum (-q11EdgeS003G029082F04AtanDown ^ 2) 3 3 = q11EdgeS003G029082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge8 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (-4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F04AtanH3 = N3.frac (144292355087264785414890481650001189873084742293999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_662db0c16c0b2438
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F04AtanH4 = N3.frac (13259756645185064252187311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f08ac9445fd32df2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4269707841761852175625 : Int) * (13259756645185064252187311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-56615286927800498182045255558689867550368494375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH4) = N3.frac (-56615286927800498182045255558689867550368494375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-56615286927800498182045255558689867550368494375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144292355087264785414890481650001189873084742293999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH4)) = N3.frac (144292355087264785414890481650001189873084742293999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144292355087264785414890481650001189873084742293999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144292355087264785414890481650001189873084742293999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH4)) = q11EdgeS003G029082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F04AtanDown ^ 2) 3 2 q11EdgeS003G029082F04AtanH4 q11EdgeS003G029082F04AtanH3 q11EdgeS003G029082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b51b4b3cb1cfa00 : q11EdgeS003G029082F04AtanH2 = N3.frac (1221344584891308439710333027809062232569563354208209937047808924538127632893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanH2_exact : hsum (-q11EdgeS003G029082F04AtanDown ^ 2) 2 4 = q11EdgeS003G029082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge8 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (-4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F04AtanH2 = N3.frac (1221344584891308439710333027809062232569563354208209937047808924538127632893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b51b4b3cb1cfa00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F04AtanH3 = N3.frac (144292355087264785414890481650001189873084742293999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_662db0c16c0b2438
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4269707841761852175625 : Int) * (144292355087264785414890481650001189873084742293999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-616086200022380138178428041156059779776597265318800186092834591531574375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH3) = N3.frac (-616086200022380138178428041156059779776597265318800186092834591531574375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-616086200022380138178428041156059779776597265318800186092834591531574375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221344584891308439710333027809062232569563354208209937047808924538127632893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH3)) = N3.frac (1221344584891308439710333027809062232569563354208209937047808924538127632893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221344584891308439710333027809062232569563354208209937047808924538127632893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221344584891308439710333027809062232569563354208209937047808924538127632893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH3)) = q11EdgeS003G029082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F04AtanDown ^ 2) 2 3 q11EdgeS003G029082F04AtanH3 q11EdgeS003G029082F04AtanH2 q11EdgeS003G029082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_086ab1c3de2b4c8b : q11EdgeS003G029082F04AtanH1 = N3.frac (492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanH1_exact : hsum (-q11EdgeS003G029082F04AtanDown ^ 2) 1 5 = q11EdgeS003G029082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge8 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (-4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F04AtanH1 = N3.frac (492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_086ab1c3de2b4c8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F04AtanH2 = N3.frac (1221344584891308439710333027809062232569563354208209937047808924538127632893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b51b4b3cb1cfa00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4269707841761852175625 : Int) * (1221344584891308439710333027809062232569563354208209937047808924538127632893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1042956910320758761393588107300773085457771584076639178069388679349367675284135119879292672566625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH2) = N3.frac (-1042956910320758761393588107300773085457771584076639178069388679349367675284135119879292672566625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1042956910320758761393588107300773085457771584076639178069388679349367675284135119879292672566625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH2)) = N3.frac (492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH2)) = q11EdgeS003G029082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F04AtanDown ^ 2) 1 4 q11EdgeS003G029082F04AtanH2 q11EdgeS003G029082F04AtanH1 q11EdgeS003G029082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2a5bbfcb284d44bd : q11EdgeS003G029082F04AtanH0 = N3.frac (1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanH0_exact : hsum (-q11EdgeS003G029082F04AtanDown ^ 2) 0 6 = q11EdgeS003G029082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge8 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (-4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F04AtanH0 = N3.frac (1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a5bbfcb284d44bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F04AtanH1 = N3.frac (492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_086ab1c3de2b4c8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4269707841761852175625 : Int) * (492370048387409470271856426017865765387766973080310150679697222727583388980043831935424949409782431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2102276256648384813473936211579060442930962938921712263270749807530985104560725743331427155229841719961489775715251444375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH1) = N3.frac (-2102276256648384813473936211579060442930962938921712263270749807530985104560725743331427155229841719961489775715251444375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2102276256648384813473936211579060442930962938921712263270749807530985104560725743331427155229841719961489775715251444375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH1)) = N3.frac (1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F04AtanDown ^ 2)) * q11EdgeS003G029082F04AtanH1)) = q11EdgeS003G029082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F04AtanDown ^ 2) 0 5 q11EdgeS003G029082F04AtanH1 q11EdgeS003G029082F04AtanH0 q11EdgeS003G029082F04AtanH1_exact hBridge33
theorem q11EdgeS003G029082F04AtanP0_exact : (q11EdgeS003G029082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_05d49ce2f267b86a : q11EdgeS003G029082F04AtanP1 = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanP1_exact : (q11EdgeS003G029082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G029082F04AtanP1 = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05d49ce2f267b86a
  have hBridge2 : q11EdgeS003G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge10 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4269707841761852175625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F04AtanP0 * (q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4269707841761852175625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4269707841761852175625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F04AtanP0 * (q11EdgeS003G029082F04AtanDown ^ 2)) = q11EdgeS003G029082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04AtanDown ^ 2) 0 q11EdgeS003G029082F04AtanP0 q11EdgeS003G029082F04AtanP1 q11EdgeS003G029082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd89985c45b3d115 : q11EdgeS003G029082F04AtanP2 = N3.frac (18230405054002653697478361888754545844140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanP2_exact : (q11EdgeS003G029082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G029082F04AtanP2 = N3.frac (18230405054002653697478361888754545844140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd89985c45b3d115
  have hBridge2 : q11EdgeS003G029082F04AtanP1 = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05d49ce2f267b86a
  have hBridge3 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge10 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4269707841761852175625 : Int) * (4269707841761852175625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18230405054002653697478361888754545844140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F04AtanP1 * (q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (18230405054002653697478361888754545844140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18230405054002653697478361888754545844140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18230405054002653697478361888754545844140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F04AtanP1 * (q11EdgeS003G029082F04AtanDown ^ 2)) = q11EdgeS003G029082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04AtanDown ^ 2) 1 q11EdgeS003G029082F04AtanP1 q11EdgeS003G029082F04AtanP2 q11EdgeS003G029082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1aaa6ebeac2e06e : q11EdgeS003G029082F04AtanP3 = N3.frac (77838503417570032679847921018198194696429925442107962314697265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanP3_exact : (q11EdgeS003G029082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G029082F04AtanP3 = N3.frac (77838503417570032679847921018198194696429925442107962314697265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1aaa6ebeac2e06e
  have hBridge2 : q11EdgeS003G029082F04AtanP2 = N3.frac (18230405054002653697478361888754545844140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd89985c45b3d115
  have hBridge3 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge10 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18230405054002653697478361888754545844140625 : Int) * (4269707841761852175625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (77838503417570032679847921018198194696429925442107962314697265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F04AtanP2 * (q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (77838503417570032679847921018198194696429925442107962314697265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77838503417570032679847921018198194696429925442107962314697265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (77838503417570032679847921018198194696429925442107962314697265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F04AtanP2 * (q11EdgeS003G029082F04AtanDown ^ 2)) = q11EdgeS003G029082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04AtanDown ^ 2) 2 q11EdgeS003G029082F04AtanP2 q11EdgeS003G029082F04AtanP3 q11EdgeS003G029082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f75d877af88b446e : q11EdgeS003G029082F04AtanP4 = N3.frac (332347668433005498875842638306894023309238927214136233382021915655909888354644775390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanP4_exact : (q11EdgeS003G029082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G029082F04AtanP4 = N3.frac (332347668433005498875842638306894023309238927214136233382021915655909888354644775390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f75d877af88b446e
  have hBridge2 : q11EdgeS003G029082F04AtanP3 = N3.frac (77838503417570032679847921018198194696429925442107962314697265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1aaa6ebeac2e06e
  have hBridge3 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge10 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77838503417570032679847921018198194696429925442107962314697265625 : Int) * (4269707841761852175625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (332347668433005498875842638306894023309238927214136233382021915655909888354644775390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F04AtanP3 * (q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (332347668433005498875842638306894023309238927214136233382021915655909888354644775390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332347668433005498875842638306894023309238927214136233382021915655909888354644775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (332347668433005498875842638306894023309238927214136233382021915655909888354644775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F04AtanP3 * (q11EdgeS003G029082F04AtanDown ^ 2)) = q11EdgeS003G029082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04AtanDown ^ 2) 3 q11EdgeS003G029082F04AtanP3 q11EdgeS003G029082F04AtanP4 q11EdgeS003G029082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a8c88eb7bd9383d : q11EdgeS003G029082F04AtanP5 = N3.frac (1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanP5_exact : (q11EdgeS003G029082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G029082F04AtanP5 = N3.frac (1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a8c88eb7bd9383d
  have hBridge2 : q11EdgeS003G029082F04AtanP4 = N3.frac (332347668433005498875842638306894023309238927214136233382021915655909888354644775390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f75d877af88b446e
  have hBridge3 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge10 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (332347668433005498875842638306894023309238927214136233382021915655909888354644775390625 : Int) * (4269707841761852175625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F04AtanP4 * (q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F04AtanP4 * (q11EdgeS003G029082F04AtanDown ^ 2)) = q11EdgeS003G029082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04AtanDown ^ 2) 4 q11EdgeS003G029082F04AtanP4 q11EdgeS003G029082F04AtanP5 q11EdgeS003G029082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9824d96f6d4294e1 : q11EdgeS003G029082F04AtanP6 = N3.frac (6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanP6_exact : (q11EdgeS003G029082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G029082F04AtanP6 = N3.frac (6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9824d96f6d4294e1
  have hBridge2 : q11EdgeS003G029082F04AtanP5 = N3.frac (1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a8c88eb7bd9383d
  have hBridge3 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65343001475 : Int) * (65343001475 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4269707841761852175625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F04AtanDown ^ 2) = (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanDown) := pow_two q11EdgeS003G029082F04AtanDown
  have hBridge10 : (q11EdgeS003G029082F04AtanDown ^ 2) = N3.frac (4269707841761852175625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1419027446099671556005883372137221581428741393363078900574455631367115256501146583586972374096012115478515625 : Int) * (4269707841761852175625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F04AtanP5 * (q11EdgeS003G029082F04AtanDown ^ 2)) = N3.frac (6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F04AtanP5 * (q11EdgeS003G029082F04AtanDown ^ 2)) = q11EdgeS003G029082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F04AtanDown ^ 2) 5 q11EdgeS003G029082F04AtanP5 q11EdgeS003G029082F04AtanP6 q11EdgeS003G029082F04AtanP5_exact hBridge19
def q11EdgeS003G029082F04AtanSeries : QI := ⟨((1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Rat) / (9009 * 2 ^ 520)), ((1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G029082F04AtanShifted : QI := ⟨((1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Rat) / (9009 * 2 ^ 520)), ((1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G029082F04AtanPositive : QI := ⟨((4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G029082F04AtanValue : QI := ⟨((1661842588661 : Rat) / 1099511627776), ((1661842588663 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_add845d2a51116dc : q11EdgeS003G029082F04AtanSeries.lo = N3.frac (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0142b30538f6db13 : q11EdgeS003G029082F04AtanSeries.hi = N3.frac (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanSeries_exact : atser q11EdgeS003G029082F04AtanRatio = q11EdgeS003G029082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082F04AtanRatio q11EdgeS003G029082F04AtanDown q11EdgeS003G029082F04AtanUp q11EdgeS003G029082F04AtanH0 q11EdgeS003G029082F04AtanP6 q11EdgeS003G029082F04AtanSeries
    q11EdgeS003G029082F04AtanDown_exact q11EdgeS003G029082F04AtanUp_exact q11EdgeS003G029082F04AtanH0_exact q11EdgeS003G029082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F04AtanDown = N3.frac (65343001475) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082F04AtanUp = N3.frac (16335750369) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G029082F04AtanH0 = N3.frac (1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a5bbfcb284d44bd
  have hBridge7 : q11EdgeS003G029082F04AtanP6 = N3.frac (6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9824d96f6d4294e1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65343001475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65343001475 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (65343001475 : Int) * (1787396889257579267818078049986508168467555151491730182128376184275137816953110222135012802667905675465119408401398761465193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (116793877571168413751966094051933526982275004753567973741116503648445202178995361250805719213872844487078168814223726662483279360159675 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanH0) = N3.frac (116793877571168413751966094051933526982275004753567973741116503648445202178995361250805719213872844487078168814223726662483279360159675) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65343001475 : Int) * (6058832614287061657285613071686827196543470877857793068123568209505959645290741544677186301140899035901433853917181491851806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (395902308452137575945429759439511630241810132473481317290643092996011030123523401557685162874299559885733470271125324749915301799774169921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanP6) = N3.frac (395902308452137575945429759439511630241810132473481317290643092996011030123523401557685162874299559885733470271125324749915301799774169921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (395902308452137575945429759439511630241810132473481317290643092996011030123523401557685162874299559885733470271125324749915301799774169921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (395902308452137575945429759439511630241810132473481317290643092996011030123523401557685162874299559885733470271125324749915301799774169921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanP6) / (13 : Rat)) = N3.frac (395902308452137575945429759439511630241810132473481317290643092996011030123523401557685162874299559885733470271125324749915301799774169921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((116793877571168413751966094051933526982275004753567973741116503648445202178995361250805719213872844487078168814223726662483279360159675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (395902308452137575945429759439511630241810132473481317290643092996011030123523401557685162874299559885733470271125324749915301799774169921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanH0) - ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanP6) / (13 : Rat))) = N3.frac (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((116793877571168413751966094051933526982275004753567973741116503648445202178995361250805719213872844487078168814223726662483279360159675 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (395902308452137575945429759439511630241810132473481317290643092996011030123523401557685162874299559885733470271125324749915301799774169921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1835536744193040863896562129197343740677803731373856402443334408174275906684517756340732721920206925760144283005508128877001873489701534963414636147881148345775 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanH0) + ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanP6) / (13 : Rat))) = N3.frac (1835536744193040863896562129197343740677803731373856402443334408174275906684517756340732721920206925760144283005508128877001873489701534963414636147881148345775) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16335750369 : Int) * 1099511627776 - (65343001475 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G029082F04AtanUp - q11EdgeS003G029082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1835536744193040863896562129197343740677803731373856402443334408174275906684517756340732721920206925760144283005508128877001873489701534963414636147881148345775 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanH0) + ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F04AtanUp - q11EdgeS003G029082F04AtanDown)) = N3.frac (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082F04AtanSeries.lo = N3.frac (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_add845d2a51116dc
  have hBridge52 : q11EdgeS003G029082F04AtanSeries.hi = N3.frac (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0142b30538f6db13
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanH0) - ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanP6) / (13 : Rat))) = q11EdgeS003G029082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanH0) + ((q11EdgeS003G029082F04AtanDown * q11EdgeS003G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F04AtanUp - q11EdgeS003G029082F04AtanDown)) = q11EdgeS003G029082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e16830dc4319f4f7 : q11EdgeS003G029082F04AtanShifted.lo = N3.frac (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b021d08e1787761 : q11EdgeS003G029082F04AtanShifted.hi = N3.frac (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanShifted_exact : atanS q11EdgeS003G029082F04AtanReduced = q11EdgeS003G029082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082F04AtanReduced q11EdgeS003G029082F04AtanRatio q11EdgeS003G029082F04AtanIndex q11EdgeS003G029082F04AtanSeries q11EdgeS003G029082F04AtanShifted
    q11EdgeS003G029082F04AtanIndex_exact q11EdgeS003G029082F04AtanRatio_exact q11EdgeS003G029082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F04AtanSeries.lo = N3.frac (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_add845d2a51116dc
  have hBridge5 : q11EdgeS003G029082F04AtanSeries.hi = N3.frac (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0142b30538f6db13
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G029082F04AtanSeries.lo) = N3.frac (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G029082F04AtanSeries.hi) = N3.frac (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G029082F04AtanShifted.lo = N3.frac (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e16830dc4319f4f7
  have hBridge17 : q11EdgeS003G029082F04AtanShifted.hi = N3.frac (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b021d08e1787761
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G029082F04AtanSeries.lo) = q11EdgeS003G029082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G029082F04AtanSeries.hi) = q11EdgeS003G029082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G029082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d5ae7cd2796fe0a1 : q11EdgeS003G029082F04AtanPositive.lo = N3.frac (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea08927e15e51494 : q11EdgeS003G029082F04AtanPositive.hi = N3.frac (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F04AtanPositive_exact : atanP q11EdgeS003G029082F04AtanMagnitude = q11EdgeS003G029082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082F04AtanMagnitude q11EdgeS003G029082F04AtanReduced q11EdgeS003G029082F04AtanShifted q11EdgeS003G029082F04AtanPositive
    q11EdgeS003G029082F04AtanReduced_exact q11EdgeS003G029082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F04AtanMagnitude = N3.frac (35260454862780207355429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (35260454862780207355429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33164957283730207355428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082F04AtanShifted.lo = N3.frac (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e16830dc4319f4f7
  have hBridge24 : q11EdgeS003G029082F04AtanShifted.hi = N3.frac (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b021d08e1787761
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1835536744221164696586358903209860550121010366622345523110603133272366051733782730335759990391870763442643282173687009699474625755366625776309344310205516541359 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F04AtanShifted.hi) = N3.frac (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1835536744193040315175962614534663480312157148210736887294490799929170141853190863869444970716772366808508539226318127250412077710001431580806341660881636627025 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F04AtanShifted.lo) = N3.frac (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082F04AtanPositive.lo = N3.frac (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5ae7cd2796fe0a1
  have hBridge46 : q11EdgeS003G029082F04AtanPositive.hi = N3.frac (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea08927e15e51494
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F04AtanShifted.hi) = q11EdgeS003G029082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F04AtanShifted.lo) = q11EdgeS003G029082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082F04AtanValue_exact : atanI q11EdgeS003G029082F04AtanArgument = q11EdgeS003G029082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082F04AtanArgument q11EdgeS003G029082F04AtanMagnitude q11EdgeS003G029082F04AtanPositive q11EdgeS003G029082F04AtanValue
    q11EdgeS003G029082F04AtanMagnitude_exact q11EdgeS003G029082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F04AtanArgument = N3.frac (35260454862780207355429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (35260454862780207355429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35260454862780207355429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F04AtanPositive.lo = N3.frac (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5ae7cd2796fe0a1
  have hBridge10 : q11EdgeS003G029082F04AtanPositive.hi = N3.frac (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea08927e15e51494
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1661842588661 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2359068892338908538376109167182530655411854595228177831851573818006955003952187307247544808428482717908750265367825066895694497383439389601684481744797579200112748749737951232 rfl
  have hInt13 : (4457224170713732086286574573579341464483782150075971805726707014911057124938866873725479430202373828459009551698814640326416625395244737393464006929616047935394161833392093057 : Int) * 1099511627776 < ((1661842588661 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 589928706314725672318773430689453420820118224052019236993923375510851933228783999246793217747924337268483548362693801076509329038748761000059188760471259199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G029082F04AtanPositive.lo) = N3.frac (1661842588661) 1099511627776 := root129_rdn_cert (1661842588661 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1661842588663 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2359126446076329957085433321595410380394179693522401903286362843426180545413507713544578106637217901253524872753582230404131955501620197159263740104108664505878453218101428223 rfl
  have hInt17 : (4457224170716414236322910394156532695936202678407625335328000882965511309086098802524710140806390333230057629516175183831469068348228576602128336708673312075008524411992655999 : Int) * 1099511627776 ≤ (1661842588663 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 589871152577304253609449276276573695837793125757795165559134350091626391767463592949759919539189153923708940976936637568071870920567953442479930401160173894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G029082F04AtanPositive.hi) = N3.frac (1661842588663) 1099511627776 := root129_rup_cert (1661842588663 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082F04AtanValue.lo = N3.frac (1661842588661) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G029082F04AtanValue.hi = N3.frac (1661842588663) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661842588661 : Int) * 1099511627776 = (1661842588661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082F04AtanPositive.lo) = q11EdgeS003G029082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661842588663 : Int) * 1099511627776 = (1661842588663 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082F04AtanPositive.hi) = q11EdgeS003G029082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082F04 : EV := ⟨⟨((3796168831843 : Rat) / 549755813888), ((118630276003 : Rat) / 17179869184)⟩, ⟨((264177176937 : Rat) / 137438953472), ((1056708707785 : Rat) / 549755813888)⟩, ⟨((1661842588661 : Rat) / 1099511627776), ((1661842588663 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G029082F04AtU_exact : edge q11EdgeS003G029082F04U q11EdgeS003G029082Y = q11EdgeS003G029082F04 := by
  refine q11Edge082_exact q11EdgeS003G029082F04U q11EdgeS003G029082Y q11EdgeS003G029082F04LogArgument q11EdgeS003G029082F04AtanArgument q11EdgeS003G029082F04LogValue q11EdgeS003G029082F04AtanValue q11EdgeS003G029082F04
    q11EdgeS003G029082F04LogArgument_exact q11EdgeS003G029082F04AtanArgument_exact q11EdgeS003G029082F04LogValue_exact q11EdgeS003G029082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F04U = N3.frac (35260454862780207355429) (5167468587700631605000) := rfl
  have hBridge5 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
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
  have hInt17 : 0 < (5167468587700631605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5167468587700631604999 rfl
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (35260454862780207355429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35260454862780207355429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082F04LogValue.lo = N3.frac (264177176937) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G029082F04LogValue.hi = N3.frac (1056708707785) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (264177176937 : Int) * (137438953472 : Int) = (264177176937 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.lo) = N3.frac (264177176937) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1056708707785 : Int) * (549755813888 : Int) = (1056708707785 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.hi) = N3.frac (1056708707785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082F04AtanValue.lo = N3.frac (1661842588661) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G029082F04AtanValue.hi = N3.frac (1661842588663) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((264177176937 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (126738223465 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.lo) - (1 : Rat)) = N3.frac (126738223465) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (142042294958601731724921536512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35260454862780207355429 : Int) * (126738223465 : Int) * (142042294958601731724921536512000 : Int) = (893769481575316766198279456588297 : Int) * 5167468587700631605000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.lo) - (1 : Rat))) = N3.frac (893769481575316766198279456588297) (142042294958601731724921536512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (1661842588661 : Int) * (8877643434912608232807596032 : Int) = (5441229877033297626800078125 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082F04AtanValue.lo) = N3.frac (5441229877033297626800078125) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (142042294958601731724921536512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (142042294958601731724921536512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((893769481575316766198279456588297 : Int) * 8877643434912608232807596032 + (5441229877033297626800078125 : Int) * 142042294958601731724921536512000) * (142042294958601731724921536512000 : Int) = (980829159607849528227080706588297 : Int) * 142042294958601731724921536512000 * 8877643434912608232807596032 := rfl
  have hBridge57 : ((q11EdgeS003G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F04AtanValue.lo)) = N3.frac (980829159607849528227080706588297) (142042294958601731724921536512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1056708707785 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (506952893897 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.hi) - (1 : Rat)) = N3.frac (506952893897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35260454862780207355429 : Int) * (506952893897 : Int) * (2840845899172034634498430730240000 : Int) = (17875389632810972153888456803916813 : Int) * 5167468587700631605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.hi) - (1 : Rat))) = N3.frac (17875389632810972153888456803916813) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (1661842588663 : Int) * (8877643434912608232807596032 : Int) = (5441229877039846056734609375 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082F04AtanValue.hi) = N3.frac (5441229877039846056734609375) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17875389632810972153888456803916813 : Int) * 8877643434912608232807596032 + (5441229877039846056734609375 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (19616583193463722892043531803916813 : Int) * 2840845899172034634498430730240000 * 8877643434912608232807596032 := rfl
  have hBridge77 : ((q11EdgeS003G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F04AtanValue.hi)) = N3.frac (19616583193463722892043531803916813) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (142042294958601731724921536512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7592337663686 : Int) * 142042294958601731724921536512000 ≤ (980829159607849528227080706588297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4776674086641722239256438505472 rfl
  have hInt80 : (980829159607849528227080706588297 : Int) * 1099511627776 < ((7592337663686 : Int)+1) * 142042294958601731724921536512000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137265620871960009485665098006527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F04AtanValue.lo))) = N3.frac (7592337663686) 1099511627776 := root129_rdn_cert (7592337663686 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7592337664192 : Int)-1) * 2840845899172034634498430730240000 < (19616583193463722892043531803916813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2235742879009975491224685288357887 rfl
  have hInt84 : (19616583193463722892043531803916813 : Int) * 1099511627776 ≤ (7592337664192 : Int) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 605103020162059143273745441882112 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F04AtanValue.hi))) = N3.frac (7592337664192) 1099511627776 := root129_rup_cert (7592337664192 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082F04.g.lo = N3.frac (3796168831843) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7592337663686 : Int) * 549755813888 = (3796168831843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F04AtanValue.lo))) = q11EdgeS003G029082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082F04.g.hi = N3.frac (118630276003) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7592337664192 : Int) * 17179869184 = (118630276003 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F04AtanValue.hi))) = q11EdgeS003G029082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082F04.l.lo = N3.frac (264177176937) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (264177176937 : Int) * 137438953472 = (264177176937 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.lo) = q11EdgeS003G029082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082F04.l.hi = N3.frac (1056708707785) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1056708707785 : Int) * 549755813888 = (1056708707785 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F04LogValue.hi) = q11EdgeS003G029082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082F04.a.lo = N3.frac (1661842588661) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1661842588661 : Int) * 1099511627776 = (1661842588661 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G029082F04AtanValue.lo = q11EdgeS003G029082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082F04.a.hi = N3.frac (1661842588663) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1661842588663 : Int) * 1099511627776 = (1661842588663 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G029082F04AtanValue.hi = q11EdgeS003G029082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082F04_exact : edge (q11EdgeS003G029082X + frequencyEdge 4) q11EdgeS003G029082Y = q11EdgeS003G029082F04 := by
  rw [q11EdgeS003G029082F04U_exact]
  exact q11EdgeS003G029082F04AtU_exact

end Li2Lean.P0.Q11Data
end
