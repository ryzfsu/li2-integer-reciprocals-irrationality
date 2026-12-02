/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G016.Coordinates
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
def q11EdgeS003G016082F04U : Rat := ((544863469694739107389 : Rat) / 79343669753721805000)
def q11EdgeS003G016082F04LogArgument : Rat := ((297375483893375234624069634717664474397321 : Rat) / 6295417929987668396101649332458025000000)
def q11EdgeS003G016082F04AtanArgument : Rat := ((544863469694739107389 : Rat) / 22344647806250000000)
theorem q11EdgeS003G016082F04U_exact : q11EdgeS003G016082X + frequencyEdge 4 = q11EdgeS003G016082F04U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 2 + (9 : Int) * 79343669753721805000) * (79343669753721805000 : Int) = (544863469694739107389 : Int) * 79343669753721805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G016082X + frequencyEdge 4) = N3.frac (544863469694739107389) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082F04U = N3.frac (544863469694739107389) (79343669753721805000) := rfl
  have hInt9 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (544863469694739107389 : Int) * 79343669753721805000 = (544863469694739107389 : Int) * 79343669753721805000 := rfl
  have hBridge12 : (q11EdgeS003G016082X + frequencyEdge 4) = q11EdgeS003G016082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082F04LogArgument_exact : q11EdgeS003G016082F04U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082F04LogArgument := by
  have hBridge1 : q11EdgeS003G016082F04U = N3.frac (544863469694739107389) (79343669753721805000) := rfl
  have hInt2 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544863469694739107389 : Int) * (544863469694739107389 : Int) * (6295417929987668396101649332458025000000 : Int) = (296876200607789881686530572217664474397321 : Int) * 79343669753721805000 * 79343669753721805000 := rfl
  have hBridge6 : (q11EdgeS003G016082F04U * q11EdgeS003G016082F04U) = N3.frac (296876200607789881686530572217664474397321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04U ^ 2) = (q11EdgeS003G016082F04U * q11EdgeS003G016082F04U) := pow_two q11EdgeS003G016082F04U
  have hBridge8 : (q11EdgeS003G016082F04U ^ 2) = N3.frac (296876200607789881686530572217664474397321) (6295417929987668396101649332458025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt10 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4468929561250000 : Int) * (4468929561250000 : Int) * (251816717199506735844065973298321 : Int) = (19971331423414117501562500000000 : Int) * 15868733950744361 * 15868733950744361 := rfl
  have hBridge14 : (q11EdgeS003G016082Y * q11EdgeS003G016082Y) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G016082Y ^ 2) = (q11EdgeS003G016082Y * q11EdgeS003G016082Y) := pow_two q11EdgeS003G016082Y
  have hBridge16 : (q11EdgeS003G016082Y ^ 2) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := hBridge15.trans hBridge14
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((296876200607789881686530572217664474397321 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 6295417929987668396101649332458025000000) * (6295417929987668396101649332458025000000 : Int) = (297375483893375234624069634717664474397321 : Int) * 6295417929987668396101649332458025000000 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082F04U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (297375483893375234624069634717664474397321) (6295417929987668396101649332458025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082F04LogArgument = N3.frac (297375483893375234624069634717664474397321) (6295417929987668396101649332458025000000) := rfl
  have hInt23 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297375483893375234624069634717664474397321 : Int) * 6295417929987668396101649332458025000000 = (297375483893375234624069634717664474397321 : Int) * 6295417929987668396101649332458025000000 := rfl
  have hBridge26 : ((q11EdgeS003G016082F04U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082F04AtanArgument_exact : q11EdgeS003G016082F04U / q11EdgeS003G016082Y = q11EdgeS003G016082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G016082F04U = N3.frac (544863469694739107389) (79343669753721805000) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (544863469694739107389 : Int) * 15868733950744361 * (22344647806250000000 : Int) = (544863469694739107389 : Int) * 79343669753721805000 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082F04U / q11EdgeS003G016082Y) = N3.frac (544863469694739107389) (22344647806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082F04AtanArgument = N3.frac (544863469694739107389) (22344647806250000000) := rfl
  have hInt10 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (544863469694739107389 : Int) * 22344647806250000000 = (544863469694739107389 : Int) * 22344647806250000000 := rfl
  have hBridge13 : (q11EdgeS003G016082F04U / q11EdgeS003G016082Y) = q11EdgeS003G016082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082F04LogK : Int := 6
def q11EdgeS003G016082F04LogDown : Rat := ((811522279955 : Rat) / 1099511627776)
def q11EdgeS003G016082F04LogUp : Rat := ((202880569989 : Rat) / 274877906944)
def q11EdgeS003G016082F04LogY : Rat := ((-287989347821 : Rat) / 1911033907731)
theorem q11EdgeS003G016082F04LogK_exact : logRed q11EdgeS003G016082F04LogArgument = q11EdgeS003G016082F04LogK := by
  have hBridge1 : q11EdgeS003G016082F04LogArgument = N3.frac (297375483893375234624069634717664474397321) (6295417929987668396101649332458025000000) := rfl
  have hInt2 : (6295417929987668396101649332458025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3070456053404169149511387014847713177081 : Int) * 297375483893375234624069634717664474397321 + (-145038560554501033776678505604829879795105 : Int) * 6295417929987668396101649332458025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082F04LogArgument.num = (297375483893375234624069634717664474397321 : Int) ∧ q11EdgeS003G016082F04LogArgument.den = (6295417929987668396101649332458025000000 : Nat) := N3.canonical hInt2 (3070456053404169149511387014847713177081) (-145038560554501033776678505604829879795105) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 297375483893375234624069634717664474397321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (297375483893375234624069634717664474397321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 297375483893375234624069634717664474397321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6295417929987668396101649332458025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6295417929987668396101649332458025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6295417929987668396101649332458025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201453373759605388675252778638656800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297375483893375234624069634717664474397321 : Int) * 1 * (201453373759605388675252778638656800000000 : Int) = (297375483893375234624069634717664474397321 : Int) * 6295417929987668396101649332458025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082F04LogArgument / pow2z (5 : Int)) = N3.frac (297375483893375234624069634717664474397321) (201453373759605388675252778638656800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (201453373759605388675252778638656800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201453373759605388675252778638656799999999 rfl
  have hInt41 : (4 : Int) * 201453373759605388675252778638656800000000 < (297375483893375234624069634717664474397321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86312956641704149171197789598366223191962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G016082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G016082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 297375483893375234624069634717664474397321 : Int) - (Nat.log2 6295417929987668396101649332458025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G016082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G016082F04LogDown_exact : rdn (q11EdgeS003G016082F04LogArgument / pow2z q11EdgeS003G016082F04LogK) = q11EdgeS003G016082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogArgument = N3.frac (297375483893375234624069634717664474397321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402906747519210777350505557277313600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297375483893375234624069634717664474397321 : Int) * 1 * (402906747519210777350505557277313600000000 : Int) = (297375483893375234624069634717664474397321 : Int) * 6295417929987668396101649332458025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F04LogArgument / pow2z q11EdgeS003G016082F04LogK) = N3.frac (297375483893375234624069634717664474397321) (402906747519210777350505557277313600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402906747519210777350505557277313600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (811522279955 : Int) * 402906747519210777350505557277313600000000 ≤ (297375483893375234624069634717664474397321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237204046586575484409613556077001283588096 rfl
  have hInt18 : (297375483893375234624069634717664474397321 : Int) * 1099511627776 < ((811522279955 : Int)+1) * 402906747519210777350505557277313600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165702700932635292940892001200312316411903 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082F04LogArgument / pow2z q11EdgeS003G016082F04LogK)) = N3.frac (811522279955) 1099511627776 := root129_rdn_cert (811522279955 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F04LogDown = N3.frac (811522279955) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (811522279955 : Int) * 1099511627776 = (811522279955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082F04LogArgument / pow2z q11EdgeS003G016082F04LogK)) = q11EdgeS003G016082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F04LogUp_exact : rup (q11EdgeS003G016082F04LogArgument / pow2z q11EdgeS003G016082F04LogK) = q11EdgeS003G016082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G016082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G016082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogArgument = N3.frac (297375483893375234624069634717664474397321) (6295417929987668396101649332458025000000) := rfl
  have hInt10 : (6295417929987668396101649332458025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402906747519210777350505557277313600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297375483893375234624069634717664474397321 : Int) * 1 * (402906747519210777350505557277313600000000 : Int) = (297375483893375234624069634717664474397321 : Int) * 6295417929987668396101649332458025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F04LogArgument / pow2z q11EdgeS003G016082F04LogK) = N3.frac (297375483893375234624069634717664474397321) (402906747519210777350505557277313600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402906747519210777350505557277313600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((811522279956 : Int)-1) * 402906747519210777350505557277313600000000 < (297375483893375234624069634717664474397321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237204046586575484409613556077001283588095 rfl
  have hInt18 : (297375483893375234624069634717664474397321 : Int) * 1099511627776 ≤ (811522279956 : Int) * 402906747519210777350505557277313600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165702700932635292940892001200312316411904 rfl
  have hBridge19 : (rup (q11EdgeS003G016082F04LogArgument / pow2z q11EdgeS003G016082F04LogK)) = N3.frac (811522279956) 1099511627776 := root129_rup_cert (811522279956 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082F04LogUp = N3.frac (202880569989) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (811522279956 : Int) * 274877906944 = (202880569989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082F04LogArgument / pow2z q11EdgeS003G016082F04LogK)) = q11EdgeS003G016082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082F04LogY_exact : logCoordinate q11EdgeS003G016082F04LogDown = q11EdgeS003G016082F04LogY := by
  have hBridge1 : q11EdgeS003G016082F04LogDown = N3.frac (811522279955) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((811522279955 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-287989347821 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082F04LogDown - (1 : Rat)) = N3.frac (-287989347821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((811522279955 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1911033907731 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082F04LogDown + (1 : Rat)) = N3.frac (1911033907731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-287989347821 : Int) * 1099511627776 * (1911033907731 : Int) = (-287989347821 : Int) * 1099511627776 * (1911033907731 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082F04LogDown - (1 : Rat)) / (q11EdgeS003G016082F04LogDown + (1 : Rat))) = N3.frac (-287989347821) (1911033907731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082F04LogDown = ((q11EdgeS003G016082F04LogDown - (1 : Rat)) / (q11EdgeS003G016082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082F04LogDown = N3.frac (-287989347821) (1911033907731) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt23 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-287989347821 : Int) * 1911033907731 = (-287989347821 : Int) * 1911033907731 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082F04LogDown = q11EdgeS003G016082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082F04LogH0 : Rat := ((36005349440824830722433666982682000897817413839965877252795351423583480292615389423890800226747199407441351238186100250637876 : Rat) / 35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055)
def q11EdgeS003G016082F04LogH1 : Rat := ((3306455643392072984262474491101702565055086781120971852104482349226079830140927551085099059243267581 : Rat) / 9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255)
def q11EdgeS003G016082F04LogH2 : Rat := ((544648209312877150133448230334487179475671913691741246399011659795884260256 : Rat) / 2679002054756487925351414596167876128663580447118711062189312102310096643455)
def q11EdgeS003G016082F04LogH3 : Rat := ((149351780240612112553625730832124246141281826250151 : Rat) / 1026985464072151772908999016703679879341375909426717)
def q11EdgeS003G016082F04LogH4 : Rat := ((4546555260177673632698260 : Rat) / 40172556561473778437251971)
def q11EdgeS003G016082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F04LogP1 : Rat := ((82937864458364917448041 : Rat) / 3652050596497616221568361)
def q11EdgeS003G016082F04LogP2 : Rat := ((6878689360914110581452100595997440755934737681 : Rat) / 13337473559378594453363623593554284147290596226321)
def q11EdgeS003G016082F04LogP3 : Rat := ((570503805866691300151549442494587533948170534100186032298093282332921 : Rat) / 48709128268299780460934810839415929612065099038522019312532947314729029881)
def q11EdgeS003G016082F04LogP4 : Rat := ((47316367323952975061831553593797206068317002518113953983788582757097701332400912842281257761 : Rat) / 177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041)
def q11EdgeS003G016082F04LogP5 : Rat := ((3924318459776218590458467041181768751154029441789505844968627321000281325674625141978521434277482699044907845496201 : Rat) / 649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801)
def q11EdgeS003G016082F04LogP6 : Rat := ((325474592508379394744865876935964926728781784029165164734418780244677394430356828624181869282873714598257531034069720890958551184280392241 : Rat) / 2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161)
theorem q11EdgeS003G016082F04LogH6_exact : hsum (q11EdgeS003G016082F04LogY ^ 2) 6 0 = q11EdgeS003G016082F04LogH6 := by
  have hBridge1 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt2 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge6 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge8 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082F04LogH5_exact : hsum (q11EdgeS003G016082F04LogY ^ 2) 5 1 = q11EdgeS003G016082F04LogH5 := by
  have hBridge1 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt2 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge6 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge8 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82937864458364917448041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3652050596497616221568361 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH6)) = q11EdgeS003G016082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 5 0 q11EdgeS003G016082F04LogH6 q11EdgeS003G016082F04LogH5 q11EdgeS003G016082F04LogH6_exact hBridge32
theorem q11EdgeS003G016082F04LogH4_exact : hsum (q11EdgeS003G016082F04LogY ^ 2) 4 2 = q11EdgeS003G016082F04LogH4 := by
  have hBridge1 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt2 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge6 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge8 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogH4 = N3.frac (4546555260177673632698260) (40172556561473778437251971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40172556561473778437251971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82937864458364917448041 : Int) * (1 : Int) * (40172556561473778437251971 : Int) = (82937864458364917448041 : Int) * 3652050596497616221568361 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH5) = N3.frac (82937864458364917448041) (40172556561473778437251971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40172556561473778437251971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40172556561473778437251971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40172556561473778437251971 + (82937864458364917448041 : Int) * 9) * (40172556561473778437251971 : Int) = (4546555260177673632698260 : Int) * 9 * 40172556561473778437251971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH5)) = N3.frac (4546555260177673632698260) (40172556561473778437251971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40172556561473778437251971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40172556561473778437251971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4546555260177673632698260 : Int) * 40172556561473778437251971 = (4546555260177673632698260 : Int) * 40172556561473778437251971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH5)) = q11EdgeS003G016082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 4 1 q11EdgeS003G016082F04LogH5 q11EdgeS003G016082F04LogH4 q11EdgeS003G016082F04LogH5_exact hBridge32
theorem q11EdgeS003G016082F04LogH3_exact : hsum (q11EdgeS003G016082F04LogY ^ 2) 3 3 = q11EdgeS003G016082F04LogH3 := by
  have hBridge1 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt2 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge6 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge8 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogH3 = N3.frac (149351780240612112553625730832124246141281826250151) (1026985464072151772908999016703679879341375909426717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F04LogH4 = N3.frac (4546555260177673632698260) (40172556561473778437251971) := rfl
  have hInt19 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40172556561473778437251971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146712209153164538986999859529097125620196558489531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82937864458364917448041 : Int) * (4546555260177673632698260 : Int) * (146712209153164538986999859529097125620196558489531 : Int) = (377081583921081938089410186146731503012181108660 : Int) * 3652050596497616221568361 * 40172556561473778437251971 := rfl
  have hBridge23 : ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH4) = N3.frac (377081583921081938089410186146731503012181108660) (146712209153164538986999859529097125620196558489531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146712209153164538986999859529097125620196558489531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1026985464072151772908999016703679879341375909426717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146712209153164538986999859529097125620196558489531 + (377081583921081938089410186146731503012181108660 : Int) * 7) * (1026985464072151772908999016703679879341375909426717 : Int) = (149351780240612112553625730832124246141281826250151 : Int) * 7 * 146712209153164538986999859529097125620196558489531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH4)) = N3.frac (149351780240612112553625730832124246141281826250151) (1026985464072151772908999016703679879341375909426717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1026985464072151772908999016703679879341375909426717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1026985464072151772908999016703679879341375909426717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149351780240612112553625730832124246141281826250151 : Int) * 1026985464072151772908999016703679879341375909426717 = (149351780240612112553625730832124246141281826250151 : Int) * 1026985464072151772908999016703679879341375909426717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH4)) = q11EdgeS003G016082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 3 2 q11EdgeS003G016082F04LogH4 q11EdgeS003G016082F04LogH3 q11EdgeS003G016082F04LogH4_exact hBridge32
theorem q11EdgeS003G016082F04LogH2_exact : hsum (q11EdgeS003G016082F04LogY ^ 2) 2 4 = q11EdgeS003G016082F04LogH2 := by
  have hBridge1 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt2 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge6 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge8 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogH2 = N3.frac (544648209312877150133448230334487179475671913691741246399011659795884260256) (2679002054756487925351414596167876128663580447118711062189312102310096643455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F04LogH3 = N3.frac (149351780240612112553625730832124246141281826250151) (1026985464072151772908999016703679879341375909426717) := rfl
  have hInt19 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1026985464072151772908999016703679879341375909426717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (535800410951297585070282919233575225732716089423742212437862420462019328691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82937864458364917448041 : Int) * (149351780240612112553625730832124246141281826250151 : Int) * (535800410951297585070282919233575225732716089423742212437862420462019328691 : Int) = (1769559672315913012633062220182390748591164853599806792229847866772986313 : Int) * 3652050596497616221568361 * 1026985464072151772908999016703679879341375909426717 := rfl
  have hBridge23 : ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH3) = N3.frac (1769559672315913012633062220182390748591164853599806792229847866772986313) (535800410951297585070282919233575225732716089423742212437862420462019328691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (535800410951297585070282919233575225732716089423742212437862420462019328691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2679002054756487925351414596167876128663580447118711062189312102310096643455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 535800410951297585070282919233575225732716089423742212437862420462019328691 + (1769559672315913012633062220182390748591164853599806792229847866772986313 : Int) * 5) * (2679002054756487925351414596167876128663580447118711062189312102310096643455 : Int) = (544648209312877150133448230334487179475671913691741246399011659795884260256 : Int) * 5 * 535800410951297585070282919233575225732716089423742212437862420462019328691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH3)) = N3.frac (544648209312877150133448230334487179475671913691741246399011659795884260256) (2679002054756487925351414596167876128663580447118711062189312102310096643455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2679002054756487925351414596167876128663580447118711062189312102310096643455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2679002054756487925351414596167876128663580447118711062189312102310096643455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (544648209312877150133448230334487179475671913691741246399011659795884260256 : Int) * 2679002054756487925351414596167876128663580447118711062189312102310096643455 = (544648209312877150133448230334487179475671913691741246399011659795884260256 : Int) * 2679002054756487925351414596167876128663580447118711062189312102310096643455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH3)) = q11EdgeS003G016082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 2 3 q11EdgeS003G016082F04LogH3 q11EdgeS003G016082F04LogH2 q11EdgeS003G016082F04LogH3_exact hBridge32
theorem q11EdgeS003G016082F04LogH1_exact : hsum (q11EdgeS003G016082F04LogY ^ 2) 1 5 = q11EdgeS003G016082F04LogH1 := by
  have hBridge1 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt2 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge6 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge8 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogH1 = N3.frac (3306455643392072984262474491101702565055086781120971852104482349226079830140927551085099059243267581) (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F04LogH2 = N3.frac (544648209312877150133448230334487179475671913691741246399011659795884260256) (2679002054756487925351414596167876128663580447118711062189312102310096643455) := rfl
  have hInt19 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2679002054756487925351414596167876128663580447118711062189312102310096643455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82937864458364917448041 : Int) * (544648209312877150133448230334487179475671913691741246399011659795884260256 : Int) * (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 : Int) = (45171959361482570026395801479387700445101245311609804035037378648086284639085042144455618601358496 : Int) * 3652050596497616221568361 * 2679002054756487925351414596167876128663580447118711062189312102310096643455 := rfl
  have hBridge23 : ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH2) = N3.frac (45171959361482570026395801479387700445101245311609804035037378648086284639085042144455618601358496) (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 + (45171959361482570026395801479387700445101245311609804035037378648086284639085042144455618601358496 : Int) * 3) * (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 : Int) = (3306455643392072984262474491101702565055086781120971852104482349226079830140927551085099059243267581 : Int) * 3 * 9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH2)) = N3.frac (3306455643392072984262474491101702565055086781120971852104482349226079830140927551085099059243267581) (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3306455643392072984262474491101702565055086781120971852104482349226079830140927551085099059243267581 : Int) * 9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 = (3306455643392072984262474491101702565055086781120971852104482349226079830140927551085099059243267581 : Int) * 9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH2)) = q11EdgeS003G016082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 1 4 q11EdgeS003G016082F04LogH2 q11EdgeS003G016082F04LogH1 q11EdgeS003G016082F04LogH2_exact hBridge32
theorem q11EdgeS003G016082F04LogH0_exact : hsum (q11EdgeS003G016082F04LogY ^ 2) 0 6 = q11EdgeS003G016082F04LogH0 := by
  have hBridge1 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt2 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge6 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge8 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082F04LogH0 = N3.frac (36005349440824830722433666982682000897817413839965877252795351423583480292615389423890800226747199407441351238186100250637876) (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082F04LogH1 = N3.frac (3306455643392072984262474491101702565055086781120971852104482349226079830140927551085099059243267581) (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255) := rfl
  have hInt19 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82937864458364917448041 : Int) * (3306455643392072984262474491101702565055086781120971852104482349226079830140927551085099059243267581 : Int) * (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 : Int) = (274230369989247515875852074456901415779382408218668802823827237319941791125092821873271386634352080691124279176268627258821 : Int) * 3652050596497616221568361 * 9783851052091771242708236068866944593829956607428086144208334911733980636505527526821930321925727255 := rfl
  have hBridge23 : ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH1) = N3.frac (274230369989247515875852074456901415779382408218668802823827237319941791125092821873271386634352080691124279176268627258821) (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 + (274230369989247515875852074456901415779382408218668802823827237319941791125092821873271386634352080691124279176268627258821 : Int) * 1) * (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 : Int) = (36005349440824830722433666982682000897817413839965877252795351423583480292615389423890800226747199407441351238186100250637876 : Int) * 1 * 35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH1)) = N3.frac (36005349440824830722433666982682000897817413839965877252795351423583480292615389423890800226747199407441351238186100250637876) (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36005349440824830722433666982682000897817413839965877252795351423583480292615389423890800226747199407441351238186100250637876 : Int) * 35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 = (36005349440824830722433666982682000897817413839965877252795351423583480292615389423890800226747199407441351238186100250637876 : Int) * 35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082F04LogY ^ 2) * q11EdgeS003G016082F04LogH1)) = q11EdgeS003G016082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 0 5 q11EdgeS003G016082F04LogH1 q11EdgeS003G016082F04LogH0 q11EdgeS003G016082F04LogH1_exact hBridge32
theorem q11EdgeS003G016082F04LogP0_exact : (q11EdgeS003G016082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F04LogP0 := by
  have hBridge1 : q11EdgeS003G016082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082F04LogP1_exact : (q11EdgeS003G016082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F04LogP1 := by
  have hBridge1 : q11EdgeS003G016082F04LogP1 = N3.frac (82937864458364917448041) (3652050596497616221568361) := rfl
  have hBridge2 : q11EdgeS003G016082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt4 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge8 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge10 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (82937864458364917448041 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1 * 3652050596497616221568361 := rfl
  have hBridge15 : (q11EdgeS003G016082F04LogP0 * (q11EdgeS003G016082F04LogY ^ 2)) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82937864458364917448041 : Int) * 3652050596497616221568361 = (82937864458364917448041 : Int) * 3652050596497616221568361 := rfl
  have hBridge19 : (q11EdgeS003G016082F04LogP0 * (q11EdgeS003G016082F04LogY ^ 2)) = q11EdgeS003G016082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 0 q11EdgeS003G016082F04LogP0 q11EdgeS003G016082F04LogP1 q11EdgeS003G016082F04LogP0_exact hBridge19
theorem q11EdgeS003G016082F04LogP2_exact : (q11EdgeS003G016082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F04LogP2 := by
  have hBridge1 : q11EdgeS003G016082F04LogP2 = N3.frac (6878689360914110581452100595997440755934737681) (13337473559378594453363623593554284147290596226321) := rfl
  have hBridge2 : q11EdgeS003G016082F04LogP1 = N3.frac (82937864458364917448041) (3652050596497616221568361) := rfl
  have hBridge3 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt4 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge8 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge10 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge9.trans hBridge8
  have hInt11 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13337473559378594453363623593554284147290596226321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82937864458364917448041 : Int) * (82937864458364917448041 : Int) * (13337473559378594453363623593554284147290596226321 : Int) = (6878689360914110581452100595997440755934737681 : Int) * 3652050596497616221568361 * 3652050596497616221568361 := rfl
  have hBridge15 : (q11EdgeS003G016082F04LogP1 * (q11EdgeS003G016082F04LogY ^ 2)) = N3.frac (6878689360914110581452100595997440755934737681) (13337473559378594453363623593554284147290596226321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13337473559378594453363623593554284147290596226321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13337473559378594453363623593554284147290596226321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6878689360914110581452100595997440755934737681 : Int) * 13337473559378594453363623593554284147290596226321 = (6878689360914110581452100595997440755934737681 : Int) * 13337473559378594453363623593554284147290596226321 := rfl
  have hBridge19 : (q11EdgeS003G016082F04LogP1 * (q11EdgeS003G016082F04LogY ^ 2)) = q11EdgeS003G016082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 1 q11EdgeS003G016082F04LogP1 q11EdgeS003G016082F04LogP2 q11EdgeS003G016082F04LogP1_exact hBridge19
theorem q11EdgeS003G016082F04LogP3_exact : (q11EdgeS003G016082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F04LogP3 := by
  have hBridge1 : q11EdgeS003G016082F04LogP3 = N3.frac (570503805866691300151549442494587533948170534100186032298093282332921) (48709128268299780460934810839415929612065099038522019312532947314729029881) := rfl
  have hBridge2 : q11EdgeS003G016082F04LogP2 = N3.frac (6878689360914110581452100595997440755934737681) (13337473559378594453363623593554284147290596226321) := rfl
  have hBridge3 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt4 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge8 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge10 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge9.trans hBridge8
  have hInt11 : (13337473559378594453363623593554284147290596226321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48709128268299780460934810839415929612065099038522019312532947314729029881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6878689360914110581452100595997440755934737681 : Int) * (82937864458364917448041 : Int) * (48709128268299780460934810839415929612065099038522019312532947314729029881 : Int) = (570503805866691300151549442494587533948170534100186032298093282332921 : Int) * 13337473559378594453363623593554284147290596226321 * 3652050596497616221568361 := rfl
  have hBridge15 : (q11EdgeS003G016082F04LogP2 * (q11EdgeS003G016082F04LogY ^ 2)) = N3.frac (570503805866691300151549442494587533948170534100186032298093282332921) (48709128268299780460934810839415929612065099038522019312532947314729029881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48709128268299780460934810839415929612065099038522019312532947314729029881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48709128268299780460934810839415929612065099038522019312532947314729029881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570503805866691300151549442494587533948170534100186032298093282332921 : Int) * 48709128268299780460934810839415929612065099038522019312532947314729029881 = (570503805866691300151549442494587533948170534100186032298093282332921 : Int) * 48709128268299780460934810839415929612065099038522019312532947314729029881 := rfl
  have hBridge19 : (q11EdgeS003G016082F04LogP2 * (q11EdgeS003G016082F04LogY ^ 2)) = q11EdgeS003G016082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 2 q11EdgeS003G016082F04LogP2 q11EdgeS003G016082F04LogP3 q11EdgeS003G016082F04LogP2_exact hBridge19
theorem q11EdgeS003G016082F04LogP4_exact : (q11EdgeS003G016082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F04LogP4 := by
  have hBridge1 : q11EdgeS003G016082F04LogP4 = N3.frac (47316367323952975061831553593797206068317002518113953983788582757097701332400912842281257761) (177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041) := rfl
  have hBridge2 : q11EdgeS003G016082F04LogP3 = N3.frac (570503805866691300151549442494587533948170534100186032298093282332921) (48709128268299780460934810839415929612065099038522019312532947314729029881) := rfl
  have hBridge3 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt4 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge8 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge10 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge9.trans hBridge8
  have hInt11 : (48709128268299780460934810839415929612065099038522019312532947314729029881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570503805866691300151549442494587533948170534100186032298093282332921 : Int) * (82937864458364917448041 : Int) * (177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041 : Int) = (47316367323952975061831553593797206068317002518113953983788582757097701332400912842281257761 : Int) * 48709128268299780460934810839415929612065099038522019312532947314729029881 * 3652050596497616221568361 := rfl
  have hBridge15 : (q11EdgeS003G016082F04LogP3 * (q11EdgeS003G016082F04LogY ^ 2)) = N3.frac (47316367323952975061831553593797206068317002518113953983788582757097701332400912842281257761) (177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47316367323952975061831553593797206068317002518113953983788582757097701332400912842281257761 : Int) * 177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041 = (47316367323952975061831553593797206068317002518113953983788582757097701332400912842281257761 : Int) * 177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041 := rfl
  have hBridge19 : (q11EdgeS003G016082F04LogP3 * (q11EdgeS003G016082F04LogY ^ 2)) = q11EdgeS003G016082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 3 q11EdgeS003G016082F04LogP3 q11EdgeS003G016082F04LogP4 q11EdgeS003G016082F04LogP3_exact hBridge19
theorem q11EdgeS003G016082F04LogP5_exact : (q11EdgeS003G016082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F04LogP5 := by
  have hBridge1 : q11EdgeS003G016082F04LogP5 = N3.frac (3924318459776218590458467041181768751154029441789505844968627321000281325674625141978521434277482699044907845496201) (649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801) := rfl
  have hBridge2 : q11EdgeS003G016082F04LogP4 = N3.frac (47316367323952975061831553593797206068317002518113953983788582757097701332400912842281257761) (177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041) := rfl
  have hBridge3 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt4 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge8 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge10 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge9.trans hBridge8
  have hInt11 : (177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47316367323952975061831553593797206068317002518113953983788582757097701332400912842281257761 : Int) * (82937864458364917448041 : Int) * (649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801 : Int) = (3924318459776218590458467041181768751154029441789505844968627321000281325674625141978521434277482699044907845496201 : Int) * 177888200947123113503786110343035356251453756498692475349242452940617829754645955033126005853195041 * 3652050596497616221568361 := rfl
  have hBridge15 : (q11EdgeS003G016082F04LogP4 * (q11EdgeS003G016082F04LogY ^ 2)) = N3.frac (3924318459776218590458467041181768751154029441789505844968627321000281325674625141978521434277482699044907845496201) (649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924318459776218590458467041181768751154029441789505844968627321000281325674625141978521434277482699044907845496201 : Int) * 649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801 = (3924318459776218590458467041181768751154029441789505844968627321000281325674625141978521434277482699044907845496201 : Int) * 649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801 := rfl
  have hBridge19 : (q11EdgeS003G016082F04LogP4 * (q11EdgeS003G016082F04LogY ^ 2)) = q11EdgeS003G016082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 4 q11EdgeS003G016082F04LogP4 q11EdgeS003G016082F04LogP5 q11EdgeS003G016082F04LogP4_exact hBridge19
theorem q11EdgeS003G016082F04LogP6_exact : (q11EdgeS003G016082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F04LogP6 := by
  have hBridge1 : q11EdgeS003G016082F04LogP6 = N3.frac (325474592508379394744865876935964926728781784029165164734418780244677394430356828624181869282873714598257531034069720890958551184280392241) (2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161) := rfl
  have hBridge2 : q11EdgeS003G016082F04LogP5 = N3.frac (3924318459776218590458467041181768751154029441789505844968627321000281325674625141978521434277482699044907845496201) (649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801) := rfl
  have hBridge3 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hInt4 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge8 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge10 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge9.trans hBridge8
  have hInt11 : (649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3924318459776218590458467041181768751154029441789505844968627321000281325674625141978521434277482699044907845496201 : Int) * (82937864458364917448041 : Int) * (2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161 : Int) = (325474592508379394744865876935964926728781784029165164734418780244677394430356828624181869282873714598257531034069720890958551184280392241 : Int) * 649656710378828785573778452876819990582509662395403789999482257932064336390732665491227797092960860486367762891087847697801 * 3652050596497616221568361 := rfl
  have hBridge15 : (q11EdgeS003G016082F04LogP5 * (q11EdgeS003G016082F04LogY ^ 2)) = N3.frac (325474592508379394744865876935964926728781784029165164734418780244677394430356828624181869282873714598257531034069720890958551184280392241) (2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325474592508379394744865876935964926728781784029165164734418780244677394430356828624181869282873714598257531034069720890958551184280392241 : Int) * 2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161 = (325474592508379394744865876935964926728781784029165164734418780244677394430356828624181869282873714598257531034069720890958551184280392241 : Int) * 2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161 := rfl
  have hBridge19 : (q11EdgeS003G016082F04LogP5 * (q11EdgeS003G016082F04LogY ^ 2)) = q11EdgeS003G016082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04LogY ^ 2) 5 q11EdgeS003G016082F04LogP5 q11EdgeS003G016082F04LogP6 q11EdgeS003G016082F04LogP5_exact hBridge19
def q11EdgeS003G016082F04LogPositive : QI := ⟨((4238808134017 : Rat) / 1099511627776), ((4238808134113 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082F04LogPositive_exact : logPos q11EdgeS003G016082F04LogArgument q11EdgeS003G016082F04LogK = q11EdgeS003G016082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082F04LogArgument q11EdgeS003G016082F04LogK q11EdgeS003G016082F04LogDown q11EdgeS003G016082F04LogUp q11EdgeS003G016082F04LogY q11EdgeS003G016082F04LogH0 q11EdgeS003G016082F04LogP6 q11EdgeS003G016082F04LogPositive
    q11EdgeS003G016082F04LogDown_exact q11EdgeS003G016082F04LogUp_exact q11EdgeS003G016082F04LogY_exact q11EdgeS003G016082F04LogH0_exact q11EdgeS003G016082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F04LogDown = N3.frac (811522279955) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082F04LogUp = N3.frac (202880569989) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082F04LogY = N3.frac (-287989347821) (1911033907731) := rfl
  have hBridge7 : q11EdgeS003G016082F04LogH0 = N3.frac (36005349440824830722433666982682000897817413839965877252795351423583480292615389423890800226747199407441351238186100250637876) (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055) := rfl
  have hBridge8 : q11EdgeS003G016082F04LogP6 = N3.frac (325474592508379394744865876935964926728781784029165164734418780244677394430356828624181869282873714598257531034069720890958551184280392241) (2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (811522279955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811522279954 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1911033907731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1911033907730 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-287989347821 : Int) * 1 < (0 : Int) * 1911033907731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287989347820 rfl
  have hBridge16 : q11EdgeS003G016082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082F04LogY) = N3.frac (287989347821) (1911033907731) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-287989347821) (1911033907731))
  have hInt18 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-287989347821 : Int) * (36005349440824830722433666982682000897817413839965877252795351423583480292615389423890800226747199407441351238186100250637876 : Int) * (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 : Int) = (-10369157103530350032056396028276090339997773474108632254926672405658310408219712242574252473622724877587272397392205842208526548480668196 : Int) * 1911033907731 * 35731119070835583206557814908225099482038031431747208449971524186263538501490296602017528840112847326750226959009831623379055 := rfl
  have hBridge22 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0) = N3.frac (-10369157103530350032056396028276090339997773474108632254926672405658310408219712242574252473622724877587272397392205842208526548480668196) (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10369157103530350032056396028276090339997773474108632254926672405658310408219712242574252473622724877587272397392205842208526548480668196 : Int) * (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 : Int) = (-20738314207060700064112792056552180679995546948217264509853344811316620816439424485148504947245449755174544794784411684417053096961336392 : Int) * 1 * 68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) = N3.frac (-20738314207060700064112792056552180679995546948217264509853344811316620816439424485148504947245449755174544794784411684417053096961336392) (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4534079255369326260961656436305767089591220248618876909145830388422940041717281626670390233568968526015484440704162294567997117266084958955745198583711906038691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287989347821 : Int) * (325474592508379394744865876935964926728781784029165164734418780244677394430356828624181869282873714598257531034069720890958551184280392241 : Int) * (4534079255369326260961656436305767089591220248618876909145830388422940041717281626670390233568968526015484440704162294567997117266084958955745198583711906038691 : Int) = (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861 : Int) * 1911033907731 * 2372579176657680769671917597051612819000856837193339532492920435749555333862716585288062295863489871474725929421270933086091007374340863835390874161 := rfl
  have hBridge32 : ((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) = N3.frac (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861) (4534079255369326260961656436305767089591220248618876909145830388422940041717281626670390233568968526015484440704162294567997117266084958955745198583711906038691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1911033907731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-287989347821 : Int) * (-287989347821 : Int) * (3652050596497616221568361 : Int) = (82937864458364917448041 : Int) * 1911033907731 * 1911033907731 := rfl
  have hBridge37 : (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) = N3.frac (82937864458364917448041) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082F04LogY ^ 2) = (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogY) := pow_two q11EdgeS003G016082F04LogY
  have hBridge39 : (q11EdgeS003G016082F04LogY ^ 2) = N3.frac (82937864458364917448041) (3652050596497616221568361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3652050596497616221568361 - (82937864458364917448041 : Int) * 1) * (3652050596497616221568361 : Int) = (3569112732039251304120320 : Int) * 1 * 3652050596497616221568361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2)) = N3.frac (3569112732039251304120320) (3652050596497616221568361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4534079255369326260961656436305767089591220248618876909145830388422940041717281626670390233568968526015484440704162294567997117266084958955745198583711906038691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3652050596497616221568361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4431110569479283781829190313960984796904829200251714208854560272247562197145218412731012756852413100204668107724396116254147540270501935294060678075652159569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3569112732039251304120320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861 : Int) * 3652050596497616221568361 * (4431110569479283781829190313960984796904829200251714208854560272247562197145218412731012756852413100204668107724396116254147540270501935294060678075652159569920 : Int) = (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861 : Int) * 4534079255369326260961656436305767089591220248618876909145830388422940041717281626670390233568968526015484440704162294567997117266084958955745198583711906038691 * (3569112732039251304120320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))) = N3.frac (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861) (4431110569479283781829190313960984796904829200251714208854560272247562197145218412731012756852413100204668107724396116254147540270501935294060678075652159569920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4431110569479283781829190313960984796904829200251714208854560272247562197145218412731012756852413100204668107724396116254147540270501935294060678075652159569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861 : Int) * (2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960 : Int) = (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861 : Int) * 1 * 4431110569479283781829190313960984796904829200251714208854560272247562197145218412731012756852413100204668107724396116254147540270501935294060678075652159569920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2)))) = N3.frac (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861) (2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G016082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G016082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G016082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((202880569989 : Int) * 1099511627776 - (811522279955 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G016082F04LogUp - q11EdgeS003G016082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (811522279955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (811522279955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (811522279955 : Int) = (1 : Int) * 1099511627776 * (811522279955 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082F04LogUp - q11EdgeS003G016082F04LogDown) / q11EdgeS003G016082F04LogDown) = N3.frac (1) (811522279955) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4874221626427212160012109345357083276595312120276885629740016299472318416859740254004114032537654410225134918496835727879562294297552128823466745883217375526912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20738314207060700064112792056552180679995546948217264509853344811316620816439424485148504947245449755174544794784411684417053096961336392 : Int) * 2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960 - (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861 : Int) * 68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205) * (4874221626427212160012109345357083276595312120276885629740016299472318416859740254004114032537654410225134918496835727879562294297552128823466745883217375526912 : Int) = (-1480347625755229769854192108877893129098214532904769692764387623456715143779180727749037725588828843880681521581663423114642934501415483988112179439004912298803 : Int) * 68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 * 2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) = N3.frac (-1480347625755229769854192108877893129098214532904769692764387623456715143779180727749037725588828843880681521581663423114642934501415483988112179439004912298803) (4874221626427212160012109345357083276595312120276885629740016299472318416859740254004114032537654410225134918496835727879562294297552128823466745883217375526912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4874221626427212160012109345357083276595312120276885629740016299472318416859740254004114032537654410225134918496835727879562294297552128823466745883217375526912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2324209988797765808111242935827771795556694088114207091207512044654998024396772505762154594677760319817130526779573310794621607922340454494222042981728256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1480347625755229769854192108877893129098214532904769692764387623456715143779180727749037725588828843880681521581663423114642934501415483988112179439004912298803 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 4874221626427212160012109345357083276595312120276885629740016299472318416859740254004114032537654410225134918496835727879562294297552128823466745883217375526912) * (2324209988797765808111242935827771795556694088114207091207512044654998024396772505762154594677760319817130526779573310794621607922340454494222042981728256000000000000000000000 : Int) = (8960232849568733670545259392565569858170435379709474708908699619908470531901876338173305249611899555460692457339083024269506224706795732087897980497277390435794347367422361137 : Int) * 4874221626427212160012109345357083276595312120276885629740016299472318416859740254004114032537654410225134918496835727879562294297552128823466745883217375526912 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) + ((q11EdgeS003G016082F04LogK : Rat) * L2.lo)) = N3.frac (8960232849568733670545259392565569858170435379709474708908699619908470531901876338173305249611899555460692457339083024269506224706795732087897980497277390435794347367422361137) (2324209988797765808111242935827771795556694088114207091207512044654998024396772505762154594677760319817130526779573310794621607922340454494222042981728256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20738314207060700064112792056552180679995546948217264509853344811316620816439424485148504947245449755174544794784411684417053096961336392 : Int) * 2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960 + (93733215628793914370208638586905785027951916932384149434957293194158961628540040879792001244467474031855873385503406650830652211103957348683658656861 : Int) * 68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205) * (8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520 : Int) = (-2467246042238006035145831476081625198859715131302968763769828943238171756208135494305769242862906730675041059735829300364046575396267690432091278507994690347691 : Int) * 68283380105540582370632580369442020996535363250970472577099705281349389894306573482531789037880846529856483234467703285674414935307974205 * 2215555284739641890914595156980492398452414600125857104427280136123781098572609206365506378426206550102334053862198058127073770135250967647030339037826079784960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) = N3.frac (-2467246042238006035145831476081625198859715131302968763769828943238171756208135494305769242862906730675041059735829300364046575396267690432091278507994690347691) (8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (811522279955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2467246042238006035145831476081625198859715131302968763769828943238171756208135494305769242862906730675041059735829300364046575396267690432091278507994690347691 : Int) * 811522279955 + (1 : Int) * 8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520) * (8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520 : Int) = (-2467246042227995585757846108028457033875605219309001328182572677169510573992809316740906108835632666079480286070019254648740383675130082497761022980793014411947 : Int) * 8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520 * 811522279955 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) + ((q11EdgeS003G016082F04LogUp - q11EdgeS003G016082F04LogDown) / q11EdgeS003G016082F04LogDown)) = N3.frac (-2467246042227995585757846108028457033875605219309001328182572677169510573992809316740906108835632666079480286070019254648740383675130082497761022980793014411947) (8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (774736662932588602703747645275923931852231362704735697069170681551666008132257501920718198225920106605710175593191103598207202640780151498074014327242752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2467246042227995585757846108028457033875605219309001328182572677169510573992809316740906108835632666079480286070019254648740383675130082497761022980793014411947 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520) * (774736662932588602703747645275923931852231362704735697069170681551666008132257501920718198225920106605710175593191103598207202640780151498074014327242752000000000000000000000 : Int) = (2986744283256085931949625269485640866110288135976790698409352797693722868932250182128612426379951169060153983820033143250082815800289238611274141472520937972352121296816483141 : Int) * 8123702710712020266686848908928472127658853533794809382900027165787197361432900423340190054229424017041891530828059546465937157162586881372444576472028959211520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) + ((q11EdgeS003G016082F04LogUp - q11EdgeS003G016082F04LogDown) / q11EdgeS003G016082F04LogDown)) + ((q11EdgeS003G016082F04LogK : Rat) * L2.hi)) = N3.frac (2986744283256085931949625269485640866110288135976790698409352797693722868932250182128612426379951169060153983820033143250082815800289238611274141472520937972352121296816483141) (774736662932588602703747645275923931852231362704735697069170681551666008132257501920718198225920106605710175593191103598207202640780151498074014327242752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2324209988797765808111242935827771795556694088114207091207512044654998024396772505762154594677760319817130526779573310794621607922340454494222042981728256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4238808134017 : Int) * 2324209988797765808111242935827771795556694088114207091207512044654998024396772505762154594677760319817130526779573310794621607922340454494222042981728256000000000000000000000 ≤ (8960232849568733670545259392565569858170435379709474708908699619908470531901876338173305249611899555460692457339083024269506224706795732087897980497277390435794347367422361137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1775139437655708225232467559444778210307640493284630315890376335855882506661203507385491831180558463169219796968881050249277555049264127335445853138052537534140647044192141312 rfl
  have hInt115 : (8960232849568733670545259392565569858170435379709474708908699619908470531901876338173305249611899555460692457339083024269506224706795732087897980497277390435794347367422361137 : Int) * 1099511627776 < ((4238808134017 : Int)+1) * 2324209988797765808111242935827771795556694088114207091207512044654998024396772505762154594677760319817130526779573310794621607922340454494222042981728256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549070551142057582878775376382993585249053594829576775317135708799115517735568998376662763497201856647910729810692260545344052873076327158776189843675718465859352955807858687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) + ((q11EdgeS003G016082F04LogK : Rat) * L2.lo))) = N3.frac (4238808134017) 1099511627776 := root129_rdn_cert (4238808134017 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (774736662932588602703747645275923931852231362704735697069170681551666008132257501920718198225920106605710175593191103598207202640780151498074014327242752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4238808134113 : Int)-1) * 774736662932588602703747645275923931852231362704735697069170681551666008132257501920718198225920106605710175593191103598207202640780151498074014327242752000000000000000000000 < (2986744283256085931949625269485640866110288135976790698409352797693722868932250182128612426379951169060153983820033143250082815800289238611274141472520937972352121296816483141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118095431676610703626877984065915278034142884632344907612117461025256979829351536266117228989599720349543358213581873257199905541906763695001509427253546509287425108571324415 rfl
  have hInt119 : (2986744283256085931949625269485640866110288135976790698409352797693722868932250182128612426379951169060153983820033143250082815800289238611274141472520937972352121296816483141 : Int) * 1099511627776 ≤ (4238808134113 : Int) * 774736662932588602703747645275923931852231362704735697069170681551666008132257501920718198225920106605710175593191103598207202640780151498074014327242752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656641231255977899076869661210008653818088478072390789457053220526409028302905965654600969236320386256166817379609230341007297098873387803072504899989205490712574891428675584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) + ((q11EdgeS003G016082F04LogUp - q11EdgeS003G016082F04LogDown) / q11EdgeS003G016082F04LogDown)) + ((q11EdgeS003G016082F04LogK : Rat) * L2.hi))) = N3.frac (4238808134113) 1099511627776 := root129_rup_cert (4238808134113 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082F04LogPositive.lo = N3.frac (4238808134017) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G016082F04LogPositive.hi = N3.frac (4238808134113) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4238808134017 : Int) * 1099511627776 = (4238808134017 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) + ((q11EdgeS003G016082F04LogK : Rat) * L2.lo))) = q11EdgeS003G016082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4238808134113 : Int) * 1099511627776 = (4238808134113 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082F04LogY * q11EdgeS003G016082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082F04LogY) * q11EdgeS003G016082F04LogP6) / ((1 : Rat) - (q11EdgeS003G016082F04LogY ^ 2))))) + ((q11EdgeS003G016082F04LogUp - q11EdgeS003G016082F04LogDown) / q11EdgeS003G016082F04LogDown)) + ((q11EdgeS003G016082F04LogK : Rat) * L2.hi))) = q11EdgeS003G016082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082F04LogValue : QI := ⟨((4238808134017 : Rat) / 1099511627776), ((4238808134113 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G016082F04LogValue_exact : logI q11EdgeS003G016082F04LogArgument = q11EdgeS003G016082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082F04LogArgument q11EdgeS003G016082F04LogK q11EdgeS003G016082F04LogPositive q11EdgeS003G016082F04LogValue q11EdgeS003G016082F04LogK_exact q11EdgeS003G016082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F04LogArgument = N3.frac (297375483893375234624069634717664474397321) (6295417929987668396101649332458025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6295417929987668396101649332458025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295417929987668396101649332458024999999 rfl
  have hInt7 : (0 : Int) * 6295417929987668396101649332458025000000 < (297375483893375234624069634717664474397321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297375483893375234624069634717664474397320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F04LogPositive.lo = N3.frac (4238808134017) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G016082F04LogPositive.hi = N3.frac (4238808134113) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G016082F04LogValue.lo = N3.frac (4238808134017) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G016082F04LogValue.hi = N3.frac (4238808134113) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4238808134017 : Int) * 1099511627776 = (4238808134017 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G016082F04LogPositive.lo = q11EdgeS003G016082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4238808134113 : Int) * 1099511627776 = (4238808134113 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G016082F04LogPositive.hi = q11EdgeS003G016082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082F04AtanMagnitude : Rat := ((544863469694739107389 : Rat) / 22344647806250000000)
def q11EdgeS003G016082F04AtanReduced : Rat := ((22344647806250000000 : Rat) / 544863469694739107389)
def q11EdgeS003G016082F04AtanRatio : Rat := ((22344647806250000000 : Rat) / 544863469694739107389)
def q11EdgeS003G016082F04AtanDown : Rat := ((11272640509 : Rat) / 274877906944)
def q11EdgeS003G016082F04AtanUp : Rat := ((45090562037 : Rat) / 1099511627776)
def q11EdgeS003G016082F04AtanIndex : Nat := 0
theorem q11EdgeS003G016082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082F04AtanArgument = q11EdgeS003G016082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082F04AtanArgument = N3.frac (544863469694739107389) (22344647806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (0 : Int) * 22344647806250000000 ≤ (544863469694739107389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544863469694739107389 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082F04AtanMagnitude = N3.frac (544863469694739107389) (22344647806250000000) := rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (544863469694739107389 : Int) * 22344647806250000000 = (544863469694739107389 : Int) * 22344647806250000000 := rfl
  have hBridge11 : q11EdgeS003G016082F04AtanArgument = q11EdgeS003G016082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082F04AtanMagnitude = q11EdgeS003G016082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G016082F04AtanMagnitude = N3.frac (544863469694739107389) (22344647806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt5 : (1 : Int) * 22344647806250000000 < (544863469694739107389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522518821888489107388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22344647806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22344647806250000000 * (544863469694739107389 : Int) = (22344647806250000000 : Int) * 1 * (544863469694739107389 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082F04AtanMagnitude) = N3.frac (22344647806250000000) (544863469694739107389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082F04AtanReduced = N3.frac (22344647806250000000) (544863469694739107389) := rfl
  have hInt14 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22344647806250000000 : Int) * 544863469694739107389 = (22344647806250000000 : Int) * 544863469694739107389 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082F04AtanMagnitude) = q11EdgeS003G016082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082F04AtanIndex_exact : atIdx q11EdgeS003G016082F04AtanReduced = q11EdgeS003G016082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G016082F04AtanReduced = N3.frac (22344647806250000000) (544863469694739107389) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (544863469694739107389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544863469694739107388 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22344647806250000000 : Int) * 8 < (1 : Int) * 544863469694739107389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366106287244739107388 rfl
  have hBridge13 : q11EdgeS003G016082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G016082F04AtanIndex]
theorem q11EdgeS003G016082F04AtanRatio_exact : (q11EdgeS003G016082F04AtanReduced - (q11EdgeS003G016082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082F04AtanReduced * ((q11EdgeS003G016082F04AtanIndex : Rat) / 4)) = q11EdgeS003G016082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G016082F04AtanReduced = N3.frac (22344647806250000000) (544863469694739107389) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G016082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G016082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G016082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22344647806250000000 : Int) * 1 - (0 : Int) * 544863469694739107389) * (544863469694739107389 : Int) = (22344647806250000000 : Int) * 544863469694739107389 * 1 := rfl
  have hBridge16 : (q11EdgeS003G016082F04AtanReduced - ((q11EdgeS003G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (22344647806250000000) (544863469694739107389) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22344647806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 544863469694739107389 * 1 := rfl
  have hBridge22 : (q11EdgeS003G016082F04AtanReduced * ((q11EdgeS003G016082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082F04AtanReduced * ((q11EdgeS003G016082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22344647806250000000 : Int) * 1 * (544863469694739107389 : Int) = (22344647806250000000 : Int) * 544863469694739107389 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F04AtanReduced - ((q11EdgeS003G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F04AtanReduced * ((q11EdgeS003G016082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22344647806250000000) (544863469694739107389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082F04AtanRatio = N3.frac (22344647806250000000) (544863469694739107389) := rfl
  have hInt35 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (544863469694739107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22344647806250000000 : Int) * 544863469694739107389 = (22344647806250000000 : Int) * 544863469694739107389 := rfl
  have hBridge38 : ((q11EdgeS003G016082F04AtanReduced - ((q11EdgeS003G016082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082F04AtanReduced * ((q11EdgeS003G016082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082F04AtanDown_exact : rdn q11EdgeS003G016082F04AtanRatio = q11EdgeS003G016082F04AtanDown := by
  have hBridge1 : q11EdgeS003G016082F04AtanRatio = N3.frac (22344647806250000000) (544863469694739107389) := rfl
  have hInt2 : 0 < (544863469694739107389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45090562036 : Int) * 544863469694739107389 ≤ (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110525261841029515996 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 < ((45090562036 : Int)+1) * 544863469694739107389 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434338207853709591392 rfl
  have hBridge5 : (rdn q11EdgeS003G016082F04AtanRatio) = N3.frac (45090562036) 1099511627776 := root129_rdn_cert (45090562036 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45090562036 : Int) * 274877906944 = (11272640509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082F04AtanRatio) = q11EdgeS003G016082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082F04AtanUp_exact : rup q11EdgeS003G016082F04AtanRatio = q11EdgeS003G016082F04AtanUp := by
  have hBridge1 : q11EdgeS003G016082F04AtanRatio = N3.frac (22344647806250000000) (544863469694739107389) := rfl
  have hInt2 : 0 < (544863469694739107389 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45090562037 : Int)-1) * 544863469694739107389 < (22344647806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110525261841029515995 rfl
  have hInt4 : (22344647806250000000 : Int) * 1099511627776 ≤ (45090562037 : Int) * 544863469694739107389 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434338207853709591393 rfl
  have hBridge5 : (rup q11EdgeS003G016082F04AtanRatio) = N3.frac (45090562037) 1099511627776 := root129_rup_cert (45090562037 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082F04AtanUp = N3.frac (45090562037) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45090562037 : Int) * 1099511627776 = (45090562037 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082F04AtanRatio) = q11EdgeS003G016082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082F04AtanH0 : Rat := ((8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G016082F04AtanH1 : Rat := ((37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G016082F04AtanH2 : Rat := ((298573257351753132132151554547087893276922947639309104693271511352839933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G016082F04AtanH3 : Rat := ((564451801888572118288418854606351037929199711215 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G016082F04AtanH4 : Rat := ((829992849168651227598767 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G016082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082F04AtanP1 : Rat := ((127072424045147779081 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G016082F04AtanP2 : Rat := ((16147400952709851454116646643946781204561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G016082F04AtanP3 : Rat := ((2051889381089769483899800369540567385346655469608563097588441 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G016082F04AtanP4 : Rat := ((260738557527575018396467337761939237415361288597043041711619468526755978127202721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G016082F04AtanP5 : Rat := ((33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G016082F04AtanP6 : Rat := ((4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G016082F04AtanH6_exact : hsum (-q11EdgeS003G016082F04AtanDown ^ 2) 6 0 = q11EdgeS003G016082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge8 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (-127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082F04AtanH5_exact : hsum (-q11EdgeS003G016082F04AtanDown ^ 2) 5 1 = q11EdgeS003G016082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge8 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (-127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-127072424045147779081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH6)) = q11EdgeS003G016082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F04AtanDown ^ 2) 5 0 q11EdgeS003G016082F04AtanH6 q11EdgeS003G016082F04AtanH5 q11EdgeS003G016082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b7385156c28f6ae4 : q11EdgeS003G016082F04AtanH4 = N3.frac (829992849168651227598767) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanH4_exact : hsum (-q11EdgeS003G016082F04AtanDown ^ 2) 4 2 = q11EdgeS003G016082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge8 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (-127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F04AtanH4 = N3.frac (829992849168651227598767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b7385156c28f6ae4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-127072424045147779081 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-127072424045147779081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH5) = N3.frac (-127072424045147779081) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-127072424045147779081 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829992849168651227598767 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH5)) = N3.frac (829992849168651227598767) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829992849168651227598767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829992849168651227598767 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH5)) = q11EdgeS003G016082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F04AtanDown ^ 2) 4 1 q11EdgeS003G016082F04AtanH5 q11EdgeS003G016082F04AtanH4 q11EdgeS003G016082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a1921fe76353bbb : q11EdgeS003G016082F04AtanH3 = N3.frac (564451801888572118288418854606351037929199711215) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanH3_exact : hsum (-q11EdgeS003G016082F04AtanDown ^ 2) 3 3 = q11EdgeS003G016082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge8 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (-127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F04AtanH3 = N3.frac (564451801888572118288418854606351037929199711215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8a1921fe76353bbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F04AtanH4 = N3.frac (829992849168651227598767) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b7385156c28f6ae4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-127072424045147779081 : Int) * (829992849168651227598767 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-105469203283999230094627042235576582623993127 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH4) = N3.frac (-105469203283999230094627042235576582623993127) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-105469203283999230094627042235576582623993127 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564451801888572118288418854606351037929199711215 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH4)) = N3.frac (564451801888572118288418854606351037929199711215) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564451801888572118288418854606351037929199711215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564451801888572118288418854606351037929199711215 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH4)) = q11EdgeS003G016082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F04AtanDown ^ 2) 3 2 q11EdgeS003G016082F04AtanH4 q11EdgeS003G016082F04AtanH3 q11EdgeS003G016082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e33c5641d172a1e4 : q11EdgeS003G016082F04AtanH2 = N3.frac (298573257351753132132151554547087893276922947639309104693271511352839933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanH2_exact : hsum (-q11EdgeS003G016082F04AtanDown ^ 2) 2 4 = q11EdgeS003G016082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge8 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (-127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F04AtanH2 = N3.frac (298573257351753132132151554547087893276922947639309104693271511352839933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e33c5641d172a1e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F04AtanH3 = N3.frac (564451801888572118288418854606351037929199711215) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8a1921fe76353bbb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-127072424045147779081 : Int) * (564451801888572118288418854606351037929199711215 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-71726258722632382223261747557154326473141943564152595441063818093415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH3) = N3.frac (-71726258722632382223261747557154326473141943564152595441063818093415) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-71726258722632382223261747557154326473141943564152595441063818093415 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298573257351753132132151554547087893276922947639309104693271511352839933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH3)) = N3.frac (298573257351753132132151554547087893276922947639309104693271511352839933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298573257351753132132151554547087893276922947639309104693271511352839933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298573257351753132132151554547087893276922947639309104693271511352839933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH3)) = q11EdgeS003G016082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F04AtanDown ^ 2) 2 3 q11EdgeS003G016082F04AtanH3 q11EdgeS003G016082F04AtanH2 q11EdgeS003G016082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee8fb0e377116d9d : q11EdgeS003G016082F04AtanH1 = N3.frac (37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanH1_exact : hsum (-q11EdgeS003G016082F04AtanDown ^ 2) 1 5 = q11EdgeS003G016082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge8 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (-127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F04AtanH1 = N3.frac (37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ee8fb0e377116d9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F04AtanH2 = N3.frac (298573257351753132132151554547087893276922947639309104693271511352839933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e33c5641d172a1e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-127072424045147779081 : Int) * (298573257351753132132151554547087893276922947639309104693271511352839933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-37940427566743010612036295889218861621654547435308308014122645367912612032016592737038841573 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH2) = N3.frac (-37940427566743010612036295889218861621654547435308308014122645367912612032016592737038841573) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-37940427566743010612036295889218861621654547435308308014122645367912612032016592737038841573 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH2)) = N3.frac (37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH2)) = q11EdgeS003G016082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F04AtanDown ^ 2) 1 4 q11EdgeS003G016082F04AtanH2 q11EdgeS003G016082F04AtanH1 q11EdgeS003G016082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f4938f07043fc8f9 : q11EdgeS003G016082F04AtanH0 = N3.frac (8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanH0_exact : hsum (-q11EdgeS003G016082F04AtanDown ^ 2) 0 6 = q11EdgeS003G016082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge8 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (-127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082F04AtanH0 = N3.frac (8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f4938f07043fc8f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082F04AtanH1 = N3.frac (37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ee8fb0e377116d9d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-127072424045147779081 : Int) * (37606484415094559863628840025916089554609481367511193603741752858701053807594445737532144666907 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-4778747134442137161470184828849424676775657096607402768369141145380425311725791214731845316943288450125649567572467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH1) = N3.frac (-4778747134442137161470184828849424676775657096607402768369141145380425311725791214731845316943288450125649567572467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-4778747134442137161470184828849424676775657096607402768369141145380425311725791214731845316943288450125649567572467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH1)) = N3.frac (8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082F04AtanDown ^ 2)) * q11EdgeS003G016082F04AtanH1)) = q11EdgeS003G016082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082F04AtanDown ^ 2) 0 5 q11EdgeS003G016082F04AtanH1 q11EdgeS003G016082F04AtanH0 q11EdgeS003G016082F04AtanH1_exact hBridge33
theorem q11EdgeS003G016082F04AtanP0_exact : (q11EdgeS003G016082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G016082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd1e76db6737805d : q11EdgeS003G016082F04AtanP1 = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanP1_exact : (q11EdgeS003G016082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G016082F04AtanP1 = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dd1e76db6737805d
  have hBridge2 : q11EdgeS003G016082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge10 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (127072424045147779081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F04AtanP0 * (q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127072424045147779081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (127072424045147779081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F04AtanP0 * (q11EdgeS003G016082F04AtanDown ^ 2)) = q11EdgeS003G016082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04AtanDown ^ 2) 0 q11EdgeS003G016082F04AtanP0 q11EdgeS003G016082F04AtanP1 q11EdgeS003G016082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_898546a4ee88a8e2 : q11EdgeS003G016082F04AtanP2 = N3.frac (16147400952709851454116646643946781204561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanP2_exact : (q11EdgeS003G016082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G016082F04AtanP2 = N3.frac (16147400952709851454116646643946781204561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_898546a4ee88a8e2
  have hBridge2 : q11EdgeS003G016082F04AtanP1 = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dd1e76db6737805d
  have hBridge3 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge10 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127072424045147779081 : Int) * (127072424045147779081 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (16147400952709851454116646643946781204561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F04AtanP1 * (q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (16147400952709851454116646643946781204561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16147400952709851454116646643946781204561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (16147400952709851454116646643946781204561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F04AtanP1 * (q11EdgeS003G016082F04AtanDown ^ 2)) = q11EdgeS003G016082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04AtanDown ^ 2) 1 q11EdgeS003G016082F04AtanP1 q11EdgeS003G016082F04AtanP2 q11EdgeS003G016082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ecf5f180557f21c : q11EdgeS003G016082F04AtanP3 = N3.frac (2051889381089769483899800369540567385346655469608563097588441) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanP3_exact : (q11EdgeS003G016082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G016082F04AtanP3 = N3.frac (2051889381089769483899800369540567385346655469608563097588441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6ecf5f180557f21c
  have hBridge2 : q11EdgeS003G016082F04AtanP2 = N3.frac (16147400952709851454116646643946781204561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_898546a4ee88a8e2
  have hBridge3 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge10 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16147400952709851454116646643946781204561 : Int) * (127072424045147779081 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2051889381089769483899800369540567385346655469608563097588441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F04AtanP2 * (q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (2051889381089769483899800369540567385346655469608563097588441) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2051889381089769483899800369540567385346655469608563097588441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2051889381089769483899800369540567385346655469608563097588441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F04AtanP2 * (q11EdgeS003G016082F04AtanDown ^ 2)) = q11EdgeS003G016082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04AtanDown ^ 2) 2 q11EdgeS003G016082F04AtanP2 q11EdgeS003G016082F04AtanP3 q11EdgeS003G016082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5cfa263e53092169 : q11EdgeS003G016082F04AtanP4 = N3.frac (260738557527575018396467337761939237415361288597043041711619468526755978127202721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanP4_exact : (q11EdgeS003G016082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G016082F04AtanP4 = N3.frac (260738557527575018396467337761939237415361288597043041711619468526755978127202721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5cfa263e53092169
  have hBridge2 : q11EdgeS003G016082F04AtanP3 = N3.frac (2051889381089769483899800369540567385346655469608563097588441) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6ecf5f180557f21c
  have hBridge3 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge10 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2051889381089769483899800369540567385346655469608563097588441 : Int) * (127072424045147779081 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (260738557527575018396467337761939237415361288597043041711619468526755978127202721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F04AtanP3 * (q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (260738557527575018396467337761939237415361288597043041711619468526755978127202721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260738557527575018396467337761939237415361288597043041711619468526755978127202721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (260738557527575018396467337761939237415361288597043041711619468526755978127202721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F04AtanP3 * (q11EdgeS003G016082F04AtanDown ^ 2)) = q11EdgeS003G016082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04AtanDown ^ 2) 3 q11EdgeS003G016082F04AtanP3 q11EdgeS003G016082F04AtanP4 q11EdgeS003G016082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_945a21932fa05d8c : q11EdgeS003G016082F04AtanP5 = N3.frac (33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanP5_exact : (q11EdgeS003G016082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G016082F04AtanP5 = N3.frac (33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_945a21932fa05d8c
  have hBridge2 : q11EdgeS003G016082F04AtanP4 = N3.frac (260738557527575018396467337761939237415361288597043041711619468526755978127202721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5cfa263e53092169
  have hBridge3 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge10 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260738557527575018396467337761939237415361288597043041711619468526755978127202721 : Int) * (127072424045147779081 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F04AtanP4 * (q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F04AtanP4 * (q11EdgeS003G016082F04AtanDown ^ 2)) = q11EdgeS003G016082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04AtanDown ^ 2) 4 q11EdgeS003G016082F04AtanP4 q11EdgeS003G016082F04AtanP5 q11EdgeS003G016082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e594cd21306b5b46 : q11EdgeS003G016082F04AtanP6 = N3.frac (4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanP6_exact : (q11EdgeS003G016082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G016082F04AtanP6 = N3.frac (4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e594cd21306b5b46
  have hBridge2 : q11EdgeS003G016082F04AtanP5 = N3.frac (33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_945a21932fa05d8c
  have hBridge3 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11272640509 : Int) * (11272640509 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (127072424045147779081 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082F04AtanDown ^ 2) = (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanDown) := pow_two q11EdgeS003G016082F04AtanDown
  have hBridge10 : (q11EdgeS003G016082F04AtanDown ^ 2) = N3.frac (127072424045147779081) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33132680547064171222637264142454572075189695438764159436007378508331054872899241534948720564210079401 : Int) * (127072424045147779081 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082F04AtanP5 * (q11EdgeS003G016082F04AtanDown ^ 2)) = N3.frac (4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082F04AtanP5 * (q11EdgeS003G016082F04AtanDown ^ 2)) = q11EdgeS003G016082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082F04AtanDown ^ 2) 5 q11EdgeS003G016082F04AtanP5 q11EdgeS003G016082F04AtanP6 q11EdgeS003G016082F04AtanP5_exact hBridge19
def q11EdgeS003G016082F04AtanSeries : QI := ⟨((7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Rat) / (3465 * 2 ^ 494)), ((7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS003G016082F04AtanShifted : QI := ⟨((7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Rat) / (3465 * 2 ^ 494)), ((7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS003G016082F04AtanPositive : QI := ⟨((5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851 : Rat) / (66089630126953125 * 2 ^ 494)), ((5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS003G016082F04AtanValue : QI := ⟨((1682043516277 : Rat) / 1099511627776), ((1682043516279 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3d83b67f8c3d781b : q11EdgeS003G016082F04AtanSeries.lo = N3.frac (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3474648799b5d681 : q11EdgeS003G016082F04AtanSeries.hi = N3.frac (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanSeries_exact : atser q11EdgeS003G016082F04AtanRatio = q11EdgeS003G016082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082F04AtanRatio q11EdgeS003G016082F04AtanDown q11EdgeS003G016082F04AtanUp q11EdgeS003G016082F04AtanH0 q11EdgeS003G016082F04AtanP6 q11EdgeS003G016082F04AtanSeries
    q11EdgeS003G016082F04AtanDown_exact q11EdgeS003G016082F04AtanUp_exact q11EdgeS003G016082F04AtanH0_exact q11EdgeS003G016082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F04AtanDown = N3.frac (11272640509) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G016082F04AtanUp = N3.frac (45090562037) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082F04AtanH0 = N3.frac (8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f4938f07043fc8f9
  have hBridge7 : q11EdgeS003G016082F04AtanP6 = N3.frac (4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e594cd21306b5b46
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11272640509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11272640509 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G016082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11272640509 : Int) * (8528218219772237267247709436858501939985805378663565891259183149211583695828138881819670190506571255012059724583247373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (96135538173796386572335988335392726669739076596512997148198956986052689781636212661278377822524122359943913734864497479647632857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanH0) = N3.frac (96135538173796386572335988335392726669739076596512997148198956986052689781636212661278377822524122359943913734864497479647632857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11272640509 : Int) * (4210250032228957262511760252799968651178846792354561394692928102816654018756396313020758128585146611414096364069816810481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (47460635066322699200219815714609007291208758955400740268743038947635531091670998881016042238179954547530624447243029082037296374829 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanP6) = N3.frac (47460635066322699200219815714609007291208758955400740268743038947635531091670998881016042238179954547530624447243029082037296374829) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (47460635066322699200219815714609007291208758955400740268743038947635531091670998881016042238179954547530624447243029082037296374829 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3650818082024823015401524285739154407016058381184672328364849149818117776282384529308926326013842657502355726711002237079792028833 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanP6) / (13 : Rat)) = N3.frac (3650818082024823015401524285739154407016058381184672328364849149818117776282384529308926326013842657502355726711002237079792028833) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((96135538173796386572335988335392726669739076596512997148198956986052689781636212661278377822524122359943913734864497479647632857 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (3650818082024823015401524285739154407016058381184672328364849149818117776282384529308926326013842657502355726711002237079792028833 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanH0) - ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanP6) / (13 : Rat))) = N3.frac (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((96135538173796386572335988335392726669739076596512997148198956986052689781636212661278377822524122359943913734864497479647632857 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (3650818082024823015401524285739154407016058381184672328364849149818117776282384529308926326013842657502355726711002237079792028833 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7263795892553141729143612077347105224679997971842857596204283873391799765630647956691164501806775927096695242409993838648739136586911042052780436057897 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanH0) + ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanP6) / (13 : Rat))) = N3.frac (7263795892553141729143612077347105224679997971842857596204283873391799765630647956691164501806775927096695242409993838648739136586911042052780436057897) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45090562037 : Int) * 274877906944 - (11272640509 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G016082F04AtanUp - q11EdgeS003G016082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((7263795892553141729143612077347105224679997971842857596204283873391799765630647956691164501806775927096695242409993838648739136586911042052780436057897 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanH0) + ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F04AtanUp - q11EdgeS003G016082F04AtanDown)) = N3.frac (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G016082F04AtanSeries.lo = N3.frac (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d83b67f8c3d781b
  have hBridge52 : q11EdgeS003G016082F04AtanSeries.hi = N3.frac (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3474648799b5d681
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanH0) - ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanP6) / (13 : Rat))) = q11EdgeS003G016082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanH0) + ((q11EdgeS003G016082F04AtanDown * q11EdgeS003G016082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G016082F04AtanUp - q11EdgeS003G016082F04AtanDown)) = q11EdgeS003G016082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ab798c106f34a13 : q11EdgeS003G016082F04AtanShifted.lo = N3.frac (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be563f9a0fa8c9fb : q11EdgeS003G016082F04AtanShifted.hi = N3.frac (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanShifted_exact : atanS q11EdgeS003G016082F04AtanReduced = q11EdgeS003G016082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082F04AtanReduced q11EdgeS003G016082F04AtanRatio q11EdgeS003G016082F04AtanIndex q11EdgeS003G016082F04AtanSeries q11EdgeS003G016082F04AtanShifted
    q11EdgeS003G016082F04AtanIndex_exact q11EdgeS003G016082F04AtanRatio_exact q11EdgeS003G016082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F04AtanSeries.lo = N3.frac (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d83b67f8c3d781b
  have hBridge5 : q11EdgeS003G016082F04AtanSeries.hi = N3.frac (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3474648799b5d681
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G016082F04AtanSeries.lo) = N3.frac (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G016082F04AtanSeries.hi) = N3.frac (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G016082F04AtanShifted.lo = N3.frac (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ab798c106f34a13
  have hBridge17 : q11EdgeS003G016082F04AtanShifted.hi = N3.frac (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be563f9a0fa8c9fb
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G016082F04AtanSeries.lo) = q11EdgeS003G016082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G016082F04AtanSeries.hi) = q11EdgeS003G016082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G016082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_41b6b823c15fd988 : q11EdgeS003G016082F04AtanPositive.lo = N3.frac (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b847935844e27b1 : q11EdgeS003G016082F04AtanPositive.hi = N3.frac (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082F04AtanPositive_exact : atanP q11EdgeS003G016082F04AtanMagnitude = q11EdgeS003G016082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082F04AtanMagnitude q11EdgeS003G016082F04AtanReduced q11EdgeS003G016082F04AtanShifted q11EdgeS003G016082F04AtanPositive
    q11EdgeS003G016082F04AtanReduced_exact q11EdgeS003G016082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F04AtanMagnitude = N3.frac (544863469694739107389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (1 : Int) * 22344647806250000000 < (544863469694739107389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522518821888489107388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082F04AtanShifted.lo = N3.frac (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ab798c106f34a13
  have hBridge24 : q11EdgeS003G016082F04AtanShifted.hi = N3.frac (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_be563f9a0fa8c9fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (7263795892714325484643405861395323272317241857381121104350303526439823032200946525223191625283592054502979450708748535440144724205451675309942022172457 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F04AtanShifted.hi) = N3.frac (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (7263795892553141703843442768915081727947434671670517555582999291782020530062243348451608312169851138985835803134064222157413950479665539089821676245207 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F04AtanShifted.lo) = N3.frac (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082F04AtanPositive.lo = N3.frac (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41b6b823c15fd988
  have hBridge46 : q11EdgeS003G016082F04AtanPositive.hi = N3.frac (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b847935844e27b1
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082F04AtanShifted.hi) = q11EdgeS003G016082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082F04AtanShifted.lo) = q11EdgeS003G016082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082F04AtanValue_exact : atanI q11EdgeS003G016082F04AtanArgument = q11EdgeS003G016082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082F04AtanArgument q11EdgeS003G016082F04AtanMagnitude q11EdgeS003G016082F04AtanPositive q11EdgeS003G016082F04AtanValue
    q11EdgeS003G016082F04AtanMagnitude_exact q11EdgeS003G016082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F04AtanArgument = N3.frac (544863469694739107389) (22344647806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22344647806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22344647806249999999 rfl
  have hInt7 : (0 : Int) * 22344647806250000000 ≤ (544863469694739107389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544863469694739107389 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082F04AtanPositive.lo = N3.frac (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41b6b823c15fd988
  have hBridge10 : q11EdgeS003G016082F04AtanPositive.hi = N3.frac (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b847935844e27b1
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1682043516277 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 478394430291426090968348775640932611667836890706239675676549075338704436426080954984914418698293437043089674547884177116567936216702912732286092142414229099696357376 rfl
  have hInt13 : (5171167199471057618959738029928690552865688225718144563988043040787445553886336294896335877931185064992544498741371176852998635953627759681600010334039312542283745851 : Int) * 1099511627776 < ((1682043516277 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2901873921847609247074536974744480278775567035648174398613131820005643399514696505551604533525143962978410424307013931737409324948526433700931239057585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS003G016082F04AtanPositive.lo) = N3.frac (1682043516277) 1099511627776 := root129_rdn_cert (1682043516277 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1682043516279 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 478394979457654537037137757847417160011372232082722731938723731171069207212463322761411460908342162266361296166424299514858812997754684896668626888171266622128914431 rfl
  have hInt17 : (5171167199474131955616042964609312211649137807395765208090515344435975637070183670487627916509573280670416753528555798417367206198226235062832030923451007675328738757 : Int) * 1099511627776 ≤ (1682043516279 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2901873372681380801005747992537995730432031694271691342350957164173278628728314137775107491315095237755138802688473809339118448167474661536548704311828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS003G016082F04AtanPositive.hi) = N3.frac (1682043516279) 1099511627776 := root129_rup_cert (1682043516279 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082F04AtanValue.lo = N3.frac (1682043516277) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G016082F04AtanValue.hi = N3.frac (1682043516279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682043516277 : Int) * 1099511627776 = (1682043516277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082F04AtanPositive.lo) = q11EdgeS003G016082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682043516279 : Int) * 1099511627776 = (1682043516279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082F04AtanPositive.hi) = q11EdgeS003G016082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082F04 : EV := ⟨⟨((1869357709831 : Rat) / 274877906944), ((7477430839655 : Rat) / 1099511627776)⟩, ⟨((4238808134017 : Rat) / 2199023255552), ((4238808134113 : Rat) / 2199023255552)⟩, ⟨((1682043516277 : Rat) / 1099511627776), ((1682043516279 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G016082F04AtU_exact : edge q11EdgeS003G016082F04U q11EdgeS003G016082Y = q11EdgeS003G016082F04 := by
  refine q11Edge082_exact q11EdgeS003G016082F04U q11EdgeS003G016082Y q11EdgeS003G016082F04LogArgument q11EdgeS003G016082F04AtanArgument q11EdgeS003G016082F04LogValue q11EdgeS003G016082F04AtanValue q11EdgeS003G016082F04
    q11EdgeS003G016082F04LogArgument_exact q11EdgeS003G016082F04AtanArgument_exact q11EdgeS003G016082F04LogValue_exact q11EdgeS003G016082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082F04U = N3.frac (544863469694739107389) (79343669753721805000) := rfl
  have hBridge5 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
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
  have hInt17 : 0 < (79343669753721805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79343669753721804999 rfl
  have hInt18 : (0 : Int) * 79343669753721805000 ≤ (544863469694739107389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544863469694739107389 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082F04LogValue.lo = N3.frac (4238808134017) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G016082F04LogValue.hi = N3.frac (4238808134113) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4238808134017 : Int) * (2199023255552 : Int) = (4238808134017 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.lo) = N3.frac (4238808134017) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4238808134113 : Int) * (2199023255552 : Int) = (4238808134113 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.hi) = N3.frac (4238808134113) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082F04AtanValue.lo = N3.frac (1682043516277) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G016082F04AtanValue.hi = N3.frac (1682043516279) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4238808134017 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2039784878465 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.lo) - (1 : Rat)) = N3.frac (2039784878465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34895714993854415539925942272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (544863469694739107389 : Int) * (2039784878465 : Int) * (34895714993854415539925942272000 : Int) = (222280853262260324163070789695577 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.lo) - (1 : Rat))) = N3.frac (222280853262260324163070789695577) (34895714993854415539925942272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (1682043516277 : Int) * (1090491093557950485622685696 : Int) = (469808374574948802716640625 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082F04AtanValue.lo) = N3.frac (469808374574948802716640625) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34895714993854415539925942272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34895714993854415539925942272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((222280853262260324163070789695577 : Int) * 1090491093557950485622685696 + (469808374574948802716640625 : Int) * 34895714993854415539925942272000) * (34895714993854415539925942272000 : Int) = (237314721248658685850003289695577 : Int) * 34895714993854415539925942272000 * 1090491093557950485622685696 := rfl
  have hBridge57 : ((q11EdgeS003G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F04AtanValue.lo)) = N3.frac (237314721248658685850003289695577) (34895714993854415539925942272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4238808134113 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2039784878561 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.hi) - (1 : Rat)) = N3.frac (2039784878561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1111328502988994125475348480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (544863469694739107389 : Int) * (2039784878561 : Int) * (1111328502988994125475348480000 : Int) = (7079008066010245311503496196097 : Int) * 79343669753721805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.hi) - (1 : Rat))) = N3.frac (7079008066010245311503496196097) (1111328502988994125475348480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (1682043516279 : Int) * (1090491093557950485622685696 : Int) = (469808374575507418911796875 : Int) * 15868733950744361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082F04AtanValue.hi) = N3.frac (469808374575507418911796875) (1090491093557950485622685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1111328502988994125475348480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1090491093557950485622685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (174478574969272077699629711360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7079008066010245311503496196097 : Int) * 1090491093557950485622685696 + (469808374575507418911796875 : Int) * 1111328502988994125475348480000) * (174478574969272077699629711360000 : Int) = (1186573606295689700931936402787229 : Int) * 1111328502988994125475348480000 * 1090491093557950485622685696 := rfl
  have hBridge77 : ((q11EdgeS003G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F04AtanValue.hi)) = N3.frac (1186573606295689700931936402787229) (174478574969272077699629711360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34895714993854415539925942272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7477430839324 : Int) * 34895714993854415539925942272000 ≤ (237314721248658685850003289695577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12493043006228072416223273418752 rfl
  have hInt80 : (237314721248658685850003289695577 : Int) * 1099511627776 < ((7477430839324 : Int)+1) * 34895714993854415539925942272000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22402671987626343123702668853247 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F04AtanValue.lo))) = N3.frac (7477430839324) 1099511627776 := root129_rdn_cert (7477430839324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (174478574969272077699629711360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7477430839655 : Int)-1) * 174478574969272077699629711360000 < (1186573606295689700931936402787229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94845441552696992805678905032703 rfl
  have hInt84 : (1186573606295689700931936402787229 : Int) * 1099511627776 ≤ (7477430839655 : Int) * 174478574969272077699629711360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79633133416575084893950806327296 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F04AtanValue.hi))) = N3.frac (7477430839655) 1099511627776 := root129_rup_cert (7477430839655 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082F04.g.lo = N3.frac (1869357709831) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7477430839324 : Int) * 274877906944 = (1869357709831 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F04AtanValue.lo))) = q11EdgeS003G016082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082F04.g.hi = N3.frac (7477430839655) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7477430839655 : Int) * 1099511627776 = (7477430839655 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082F04AtanValue.hi))) = q11EdgeS003G016082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082F04.l.lo = N3.frac (4238808134017) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4238808134017 : Int) * 2199023255552 = (4238808134017 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.lo) = q11EdgeS003G016082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082F04.l.hi = N3.frac (4238808134113) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4238808134113 : Int) * 2199023255552 = (4238808134113 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082F04LogValue.hi) = q11EdgeS003G016082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082F04.a.lo = N3.frac (1682043516277) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682043516277 : Int) * 1099511627776 = (1682043516277 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G016082F04AtanValue.lo = q11EdgeS003G016082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082F04.a.hi = N3.frac (1682043516279) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682043516279 : Int) * 1099511627776 = (1682043516279 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G016082F04AtanValue.hi = q11EdgeS003G016082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082F04_exact : edge (q11EdgeS003G016082X + frequencyEdge 4) q11EdgeS003G016082Y = q11EdgeS003G016082F04 := by
  rw [q11EdgeS003G016082F04U_exact]
  exact q11EdgeS003G016082F04AtU_exact

end Li2Lean.P0.Q11Data
end
