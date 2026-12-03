/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082F01U : Rat := ((4905531284402468702989 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082F01LogArgument : Rat := ((24173657382035548726974493672637647897534121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082F01AtanArgument : Rat := ((4905531284402468702989 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082F01U_exact : q11EdgeS003G013082X + frequencyEdge 1 = q11EdgeS003G013082F01U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 2 + (3 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (4905531284402468702989 : Int) * 1266692313233418805000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G013082X + frequencyEdge 1) = N3.frac (4905531284402468702989) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082F01U = N3.frac (4905531284402468702989) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4905531284402468702989 : Int) * 1266692313233418805000 = (4905531284402468702989 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X + frequencyEdge 1) = q11EdgeS003G013082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082F01LogArgument_exact : q11EdgeS003G013082F01U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082F01LogArgument := by
  have hBridge1 : q11EdgeS003G013082F01U = N3.frac (4905531284402468702989) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4905531284402468702989 : Int) * (4905531284402468702989 : Int) * (1604509416404629581060776268527628025000000 : Int) = (24064237182251334282848868672637647897534121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082F01U * q11EdgeS003G013082F01U) = N3.frac (24064237182251334282848868672637647897534121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01U ^ 2) = (q11EdgeS003G013082F01U * q11EdgeS003G013082F01U) := pow_two q11EdgeS003G013082F01U
  have hBridge8 : (q11EdgeS003G013082F01U ^ 2) = N3.frac (24064237182251334282848868672637647897534121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((24064237182251334282848868672637647897534121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (24173657382035548726974493672637647897534121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082F01U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (24173657382035548726974493672637647897534121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082F01LogArgument = N3.frac (24173657382035548726974493672637647897534121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24173657382035548726974493672637647897534121 : Int) * 1604509416404629581060776268527628025000000 = (24173657382035548726974493672637647897534121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082F01U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082F01AtanArgument_exact : q11EdgeS003G013082F01U / q11EdgeS003G013082Y = q11EdgeS003G013082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G013082F01U = N3.frac (4905531284402468702989) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4905531284402468702989 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (4905531284402468702989 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082F01U / q11EdgeS003G013082Y) = N3.frac (4905531284402468702989) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082F01AtanArgument = N3.frac (4905531284402468702989) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4905531284402468702989 : Int) * 330787242475000000000 = (4905531284402468702989 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082F01U / q11EdgeS003G013082Y) = q11EdgeS003G013082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082F01LogK : Int := 4
def q11EdgeS003G013082F01LogDown : Rat := ((1035332712357 : Rat) / 1099511627776)
def q11EdgeS003G013082F01LogUp : Rat := ((517666356179 : Rat) / 549755813888)
def q11EdgeS003G013082F01LogY : Rat := ((-64178915419 : Rat) / 2134844340133)
theorem q11EdgeS003G013082F01LogK_exact : logRed q11EdgeS003G013082F01LogArgument = q11EdgeS003G013082F01LogK := by
  have hBridge1 : q11EdgeS003G013082F01LogArgument = N3.frac (24173657382035548726974493672637647897534121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-188520596084482618113635647831509877727719 : Int) * 24173657382035548726974493672637647897534121 + (2840265225376614353235444404256711734422350 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082F01LogArgument.num = (24173657382035548726974493672637647897534121 : Int) ∧ q11EdgeS003G013082F01LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (-188520596084482618113635647831509877727719) (2840265225376614353235444404256711734422350) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24173657382035548726974493672637647897534121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24173657382035548726974493672637647897534121 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24173657382035548726974493672637647897534121 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25672150662474073296972420296442048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24173657382035548726974493672637647897534121 : Int) * 1 * (25672150662474073296972420296442048400000000 : Int) = (24173657382035548726974493672637647897534121 : Int) * 1604509416404629581060776268527628025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082F01LogArgument / pow2z (4 : Int)) = N3.frac (24173657382035548726974493672637647897534121) (25672150662474073296972420296442048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25672150662474073296972420296442048400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25672150662474073296972420296442048399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24173657382035548726974493672637647897534121 : Int) * 3 ≤ (4 : Int) * 25672150662474073296972420296442048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30167630503789647006966200167855249907397637 rfl
  have hBridge42 : (q11EdgeS003G013082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25672150662474073296972420296442048400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25672150662474073296972420296442048399999999 rfl
  have hInt45 : (2 : Int) * 25672150662474073296972420296442048400000000 ≤ (24173657382035548726974493672637647897534121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21176670821158499586978640425028846892602363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G013082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24173657382035548726974493672637647897534121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G013082F01LogDown_exact : rdn (q11EdgeS003G013082F01LogArgument / pow2z q11EdgeS003G013082F01LogK) = q11EdgeS003G013082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogArgument = N3.frac (24173657382035548726974493672637647897534121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25672150662474073296972420296442048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24173657382035548726974493672637647897534121 : Int) * 1 * (25672150662474073296972420296442048400000000 : Int) = (24173657382035548726974493672637647897534121 : Int) * 1604509416404629581060776268527628025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F01LogArgument / pow2z q11EdgeS003G013082F01LogK) = N3.frac (24173657382035548726974493672637647897534121) (25672150662474073296972420296442048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25672150662474073296972420296442048400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1035332712357 : Int) * 25672150662474073296972420296442048400000000 ≤ (24173657382035548726974493672637647897534121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4388158348608675896888744600613358411344896 rfl
  have hInt18 : (24173657382035548726974493672637647897534121 : Int) * 1099511627776 < ((1035332712357 : Int)+1) * 25672150662474073296972420296442048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21283992313865397400083675695828689988655103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082F01LogArgument / pow2z q11EdgeS003G013082F01LogK)) = N3.frac (1035332712357) 1099511627776 := root129_rdn_cert (1035332712357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F01LogDown = N3.frac (1035332712357) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1035332712357 : Int) * 1099511627776 = (1035332712357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082F01LogArgument / pow2z q11EdgeS003G013082F01LogK)) = q11EdgeS003G013082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F01LogUp_exact : rup (q11EdgeS003G013082F01LogArgument / pow2z q11EdgeS003G013082F01LogK) = q11EdgeS003G013082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G013082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G013082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogArgument = N3.frac (24173657382035548726974493672637647897534121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25672150662474073296972420296442048400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24173657382035548726974493672637647897534121 : Int) * 1 * (25672150662474073296972420296442048400000000 : Int) = (24173657382035548726974493672637647897534121 : Int) * 1604509416404629581060776268527628025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F01LogArgument / pow2z q11EdgeS003G013082F01LogK) = N3.frac (24173657382035548726974493672637647897534121) (25672150662474073296972420296442048400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25672150662474073296972420296442048400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1035332712358 : Int)-1) * 25672150662474073296972420296442048400000000 < (24173657382035548726974493672637647897534121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4388158348608675896888744600613358411344895 rfl
  have hInt18 : (24173657382035548726974493672637647897534121 : Int) * 1099511627776 ≤ (1035332712358 : Int) * 25672150662474073296972420296442048400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21283992313865397400083675695828689988655104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082F01LogArgument / pow2z q11EdgeS003G013082F01LogK)) = N3.frac (1035332712358) 1099511627776 := root129_rup_cert (1035332712358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082F01LogUp = N3.frac (517666356179) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1035332712358 : Int) * 549755813888 = (517666356179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082F01LogArgument / pow2z q11EdgeS003G013082F01LogK)) = q11EdgeS003G013082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082F01LogY_exact : logCoordinate q11EdgeS003G013082F01LogDown = q11EdgeS003G013082F01LogY := by
  have hBridge1 : q11EdgeS003G013082F01LogDown = N3.frac (1035332712357) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1035332712357 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-64178915419 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082F01LogDown - (1 : Rat)) = N3.frac (-64178915419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1035332712357 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2134844340133 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082F01LogDown + (1 : Rat)) = N3.frac (2134844340133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-64178915419 : Int) * 1099511627776 * (2134844340133 : Int) = (-64178915419 : Int) * 1099511627776 * (2134844340133 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082F01LogDown - (1 : Rat)) / (q11EdgeS003G013082F01LogDown + (1 : Rat))) = N3.frac (-64178915419) (2134844340133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082F01LogDown = ((q11EdgeS003G013082F01LogDown - (1 : Rat)) / (q11EdgeS003G013082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082F01LogDown = N3.frac (-64178915419) (2134844340133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt23 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-64178915419 : Int) * 2134844340133 = (-64178915419 : Int) * 2134844340133 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082F01LogDown = q11EdgeS003G013082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082F01LogH0 : Rat := ((6815477158938825614192079458920480676655364623734230438583601008015572202722661005865456909137605369066213328025406415840917772 : Rat) / 6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785)
def q11EdgeS003G013082F01LogH1 : Rat := ((498594273305004932866284264971291738442199589390996491745155994954598723564576226928128918564338830467 : Rat) / 1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065)
def q11EdgeS003G013082F01LogH2 : Rat := ((65646410302697179897031101516125586638334370225275535729606177962378558122592 : Rat) / 328020151881758352149722604731084515655470004954567215399683423473227398109585)
def q11EdgeS003G013082F01LogH3 : Rat := ((2057810818900338449109522432064740829876130977825535 : Rat) / 14394549987994741240633959103852133525182834175959653)
def q11EdgeS003G013082F01LogH4 : Rat := ((50170234321236178542544628 : Rat) / 451198475303192515251311211)
def q11EdgeS003G013082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F01LogP1 : Rat := ((4118933184359155945561 : Rat) / 4557560356597904194457689)
def q11EdgeS003G013082F01LogP2 : Rat := ((16965610577215056540933193785679815995604721 : Rat) / 20771356404032815643050446037304665981504811220721)
def q11EdgeS003G013082F01LogP3 : Rat := ((69880216399405790599765362844944117218737766969055570190750593481 : Rat) / 94666710499785960216370160095551086769255412685300783665132301146674573769)
def q11EdgeS003G013082F01LogP4 : Rat := ((287831942257711403980064701197238465235156936410802273361396655695598008041990477487841 : Rat) / 431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841)
def q11EdgeS003G013082F01LogP5 : Rat := ((1185560538483835935132945664668663040170771378573764555527745549754942055800389101900342423550447418235423801 : Rat) / 1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449)
def q11EdgeS003G013082F01LogP6 : Rat := ((4883244644027781997049731774469756321511024562043131740952657682121908243926248337813031841889658034136957115523267253353719697361 : Rat) / 8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361)
theorem q11EdgeS003G013082F01LogH6_exact : hsum (q11EdgeS003G013082F01LogY ^ 2) 6 0 = q11EdgeS003G013082F01LogH6 := by
  have hBridge1 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt2 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge6 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge8 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082F01LogH5_exact : hsum (q11EdgeS003G013082F01LogY ^ 2) 5 1 = q11EdgeS003G013082F01LogH5 := by
  have hBridge1 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt2 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge6 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge8 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4118933184359155945561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4557560356597904194457689 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH6)) = q11EdgeS003G013082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 5 0 q11EdgeS003G013082F01LogH6 q11EdgeS003G013082F01LogH5 q11EdgeS003G013082F01LogH6_exact hBridge32
theorem q11EdgeS003G013082F01LogH4_exact : hsum (q11EdgeS003G013082F01LogY ^ 2) 4 2 = q11EdgeS003G013082F01LogH4 := by
  have hBridge1 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt2 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge6 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge8 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogH4 = N3.frac (50170234321236178542544628) (451198475303192515251311211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50133163922576946139034579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4118933184359155945561 : Int) * (1 : Int) * (50133163922576946139034579 : Int) = (4118933184359155945561 : Int) * 4557560356597904194457689 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH5) = N3.frac (4118933184359155945561) (50133163922576946139034579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50133163922576946139034579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (451198475303192515251311211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50133163922576946139034579 + (4118933184359155945561 : Int) * 9) * (451198475303192515251311211 : Int) = (50170234321236178542544628 : Int) * 9 * 50133163922576946139034579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH5)) = N3.frac (50170234321236178542544628) (451198475303192515251311211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (451198475303192515251311211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (451198475303192515251311211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50170234321236178542544628 : Int) * 451198475303192515251311211 = (50170234321236178542544628 : Int) * 451198475303192515251311211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH5)) = q11EdgeS003G013082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 4 1 q11EdgeS003G013082F01LogH5 q11EdgeS003G013082F01LogH4 q11EdgeS003G013082F01LogH5_exact hBridge32
theorem q11EdgeS003G013082F01LogH3_exact : hsum (q11EdgeS003G013082F01LogY ^ 2) 3 3 = q11EdgeS003G013082F01LogH3 := by
  have hBridge1 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt2 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge6 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge8 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogH3 = N3.frac (2057810818900338449109522432064740829876130977825535) (14394549987994741240633959103852133525182834175959653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F01LogH4 = N3.frac (50170234321236178542544628) (451198475303192515251311211) := rfl
  have hInt19 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (451198475303192515251311211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2056364283999248748661994157693161932168976310851379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4118933184359155945561 : Int) * (50170234321236178542544628 : Int) * (2056364283999248748661994157693161932168976310851379 : Int) = (206647843012814349646896338796985386736380996308 : Int) * 4557560356597904194457689 * 451198475303192515251311211 := rfl
  have hBridge23 : ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH4) = N3.frac (206647843012814349646896338796985386736380996308) (2056364283999248748661994157693161932168976310851379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2056364283999248748661994157693161932168976310851379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14394549987994741240633959103852133525182834175959653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2056364283999248748661994157693161932168976310851379 + (206647843012814349646896338796985386736380996308 : Int) * 7) * (14394549987994741240633959103852133525182834175959653 : Int) = (2057810818900338449109522432064740829876130977825535 : Int) * 7 * 2056364283999248748661994157693161932168976310851379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH4)) = N3.frac (2057810818900338449109522432064740829876130977825535) (14394549987994741240633959103852133525182834175959653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14394549987994741240633959103852133525182834175959653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14394549987994741240633959103852133525182834175959653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2057810818900338449109522432064740829876130977825535 : Int) * 14394549987994741240633959103852133525182834175959653 = (2057810818900338449109522432064740829876130977825535 : Int) * 14394549987994741240633959103852133525182834175959653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH4)) = q11EdgeS003G013082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 3 2 q11EdgeS003G013082F01LogH4 q11EdgeS003G013082F01LogH3 q11EdgeS003G013082F01LogH4_exact hBridge32
theorem q11EdgeS003G013082F01LogH2_exact : hsum (q11EdgeS003G013082F01LogY ^ 2) 2 4 = q11EdgeS003G013082F01LogH2 := by
  have hBridge1 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt2 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge6 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge8 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogH2 = N3.frac (65646410302697179897031101516125586638334370225275535729606177962378558122592) (328020151881758352149722604731084515655470004954567215399683423473227398109585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F01LogH3 = N3.frac (2057810818900338449109522432064740829876130977825535) (14394549987994741240633959103852133525182834175959653) := rfl
  have hInt19 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14394549987994741240633959103852133525182834175959653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65604030376351670429944520946216903131094000990913443079936684694645479621917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4118933184359155945561 : Int) * (2057810818900338449109522432064740829876130977825535 : Int) * (65604030376351670429944520946216903131094000990913443079936684694645479621917 : Int) = (8475985269101893417316113981736701448073846872418529933898653546615700135 : Int) * 4557560356597904194457689 * 14394549987994741240633959103852133525182834175959653 := rfl
  have hBridge23 : ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH3) = N3.frac (8475985269101893417316113981736701448073846872418529933898653546615700135) (65604030376351670429944520946216903131094000990913443079936684694645479621917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65604030376351670429944520946216903131094000990913443079936684694645479621917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (328020151881758352149722604731084515655470004954567215399683423473227398109585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65604030376351670429944520946216903131094000990913443079936684694645479621917 + (8475985269101893417316113981736701448073846872418529933898653546615700135 : Int) * 5) * (328020151881758352149722604731084515655470004954567215399683423473227398109585 : Int) = (65646410302697179897031101516125586638334370225275535729606177962378558122592 : Int) * 5 * 65604030376351670429944520946216903131094000990913443079936684694645479621917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH3)) = N3.frac (65646410302697179897031101516125586638334370225275535729606177962378558122592) (328020151881758352149722604731084515655470004954567215399683423473227398109585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (328020151881758352149722604731084515655470004954567215399683423473227398109585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (328020151881758352149722604731084515655470004954567215399683423473227398109585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65646410302697179897031101516125586638334370225275535729606177962378558122592 : Int) * 328020151881758352149722604731084515655470004954567215399683423473227398109585 = (65646410302697179897031101516125586638334370225275535729606177962378558122592 : Int) * 328020151881758352149722604731084515655470004954567215399683423473227398109585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH3)) = q11EdgeS003G013082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 2 3 q11EdgeS003G013082F01LogH3 q11EdgeS003G013082F01LogH2 q11EdgeS003G013082F01LogH3_exact hBridge32
theorem q11EdgeS003G013082F01LogH1_exact : hsum (q11EdgeS003G013082F01LogY ^ 2) 1 5 = q11EdgeS003G013082F01LogH1 := by
  have hBridge1 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt2 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge6 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge8 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogH1 = N3.frac (498594273305004932866284264971291738442199589390996491745155994954598723564576226928128918564338830467) (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F01LogH2 = N3.frac (65646410302697179897031101516125586638334370225275535729606177962378558122592) (328020151881758352149722604731084515655470004954567215399683423473227398109585) := rfl
  have hInt19 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328020151881758352149722604731084515655470004954567215399683423473227398109585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4118933184359155945561 : Int) * (65646410302697179897031101516125586638334370225275535729606177962378558122592 : Int) * (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 : Int) = (270393177829836197546049684989408715797751909766945767728396817277378093489442240220079326716214112 : Int) * 4557560356597904194457689 * 328020151881758352149722604731084515655470004954567215399683423473227398109585 := rfl
  have hBridge23 : ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH2) = N3.frac (270393177829836197546049684989408715797751909766945767728396817277378093489442240220079326716214112) (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 + (270393177829836197546049684989408715797751909766945767728396817277378093489442240220079326716214112 : Int) * 3) * (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 : Int) = (498594273305004932866284264971291738442199589390996491745155994954598723564576226928128918564338830467 : Int) * 3 * 1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH2)) = N3.frac (498594273305004932866284264971291738442199589390996491745155994954598723564576226928128918564338830467) (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (498594273305004932866284264971291738442199589390996491745155994954598723564576226928128918564338830467 : Int) * 1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 = (498594273305004932866284264971291738442199589390996491745155994954598723564576226928128918564338830467 : Int) * 1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH2)) = q11EdgeS003G013082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 1 4 q11EdgeS003G013082F01LogH2 q11EdgeS003G013082F01LogH1 q11EdgeS003G013082F01LogH2_exact hBridge32
theorem q11EdgeS003G013082F01LogH0_exact : hsum (q11EdgeS003G013082F01LogY ^ 2) 0 6 = q11EdgeS003G013082F01LogH0 := by
  have hBridge1 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt2 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge6 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge8 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082F01LogH0 = N3.frac (6815477158938825614192079458920480676655364623734230438583601008015572202722661005865456909137605369066213328025406415840917772) (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082F01LogH1 = N3.frac (498594273305004932866284264971291738442199589390996491745155994954598723564576226928128918564338830467) (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065) := rfl
  have hInt19 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4118933184359155945561 : Int) * (498594273305004932866284264971291738442199589390996491745155994954598723564576226928128918564338830467 : Int) * (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 : Int) = (2053676497847423268946789200984661999977004509533545487349114388007798488303542437818943612931322699965759996199164260206987 : Int) * 4557560356597904194457689 * 1494971640381525290006214645858906989179205512443688637932282794411964036413260354063726517712867849065 := rfl
  have hBridge23 : ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH1) = N3.frac (2053676497847423268946789200984661999977004509533545487349114388007798488303542437818943612931322699965759996199164260206987) (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 + (2053676497847423268946789200984661999977004509533545487349114388007798488303542437818943612931322699965759996199164260206987 : Int) * 1) * (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 : Int) = (6815477158938825614192079458920480676655364623734230438583601008015572202722661005865456909137605369066213328025406415840917772 : Int) * 1 * 6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH1)) = N3.frac (6815477158938825614192079458920480676655364623734230438583601008015572202722661005865456909137605369066213328025406415840917772) (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6815477158938825614192079458920480676655364623734230438583601008015572202722661005865456909137605369066213328025406415840917772 : Int) * 6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 = (6815477158938825614192079458920480676655364623734230438583601008015572202722661005865456909137605369066213328025406415840917772 : Int) * 6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082F01LogY ^ 2) * q11EdgeS003G013082F01LogH1)) = q11EdgeS003G013082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 0 5 q11EdgeS003G013082F01LogH1 q11EdgeS003G013082F01LogH0 q11EdgeS003G013082F01LogH1_exact hBridge32
theorem q11EdgeS003G013082F01LogP0_exact : (q11EdgeS003G013082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F01LogP0 := by
  have hBridge1 : q11EdgeS003G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082F01LogP1_exact : (q11EdgeS003G013082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F01LogP1 := by
  have hBridge1 : q11EdgeS003G013082F01LogP1 = N3.frac (4118933184359155945561) (4557560356597904194457689) := rfl
  have hBridge2 : q11EdgeS003G013082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt4 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge8 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge10 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4118933184359155945561 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 1 * 4557560356597904194457689 := rfl
  have hBridge15 : (q11EdgeS003G013082F01LogP0 * (q11EdgeS003G013082F01LogY ^ 2)) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4118933184359155945561 : Int) * 4557560356597904194457689 = (4118933184359155945561 : Int) * 4557560356597904194457689 := rfl
  have hBridge19 : (q11EdgeS003G013082F01LogP0 * (q11EdgeS003G013082F01LogY ^ 2)) = q11EdgeS003G013082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 0 q11EdgeS003G013082F01LogP0 q11EdgeS003G013082F01LogP1 q11EdgeS003G013082F01LogP0_exact hBridge19
theorem q11EdgeS003G013082F01LogP2_exact : (q11EdgeS003G013082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F01LogP2 := by
  have hBridge1 : q11EdgeS003G013082F01LogP2 = N3.frac (16965610577215056540933193785679815995604721) (20771356404032815643050446037304665981504811220721) := rfl
  have hBridge2 : q11EdgeS003G013082F01LogP1 = N3.frac (4118933184359155945561) (4557560356597904194457689) := rfl
  have hBridge3 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt4 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge8 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge10 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge9.trans hBridge8
  have hInt11 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20771356404032815643050446037304665981504811220721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4118933184359155945561 : Int) * (4118933184359155945561 : Int) * (20771356404032815643050446037304665981504811220721 : Int) = (16965610577215056540933193785679815995604721 : Int) * 4557560356597904194457689 * 4557560356597904194457689 := rfl
  have hBridge15 : (q11EdgeS003G013082F01LogP1 * (q11EdgeS003G013082F01LogY ^ 2)) = N3.frac (16965610577215056540933193785679815995604721) (20771356404032815643050446037304665981504811220721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20771356404032815643050446037304665981504811220721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20771356404032815643050446037304665981504811220721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16965610577215056540933193785679815995604721 : Int) * 20771356404032815643050446037304665981504811220721 = (16965610577215056540933193785679815995604721 : Int) * 20771356404032815643050446037304665981504811220721 := rfl
  have hBridge19 : (q11EdgeS003G013082F01LogP1 * (q11EdgeS003G013082F01LogY ^ 2)) = q11EdgeS003G013082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 1 q11EdgeS003G013082F01LogP1 q11EdgeS003G013082F01LogP2 q11EdgeS003G013082F01LogP1_exact hBridge19
theorem q11EdgeS003G013082F01LogP3_exact : (q11EdgeS003G013082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F01LogP3 := by
  have hBridge1 : q11EdgeS003G013082F01LogP3 = N3.frac (69880216399405790599765362844944117218737766969055570190750593481) (94666710499785960216370160095551086769255412685300783665132301146674573769) := rfl
  have hBridge2 : q11EdgeS003G013082F01LogP2 = N3.frac (16965610577215056540933193785679815995604721) (20771356404032815643050446037304665981504811220721) := rfl
  have hBridge3 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt4 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge8 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge10 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge9.trans hBridge8
  have hInt11 : (20771356404032815643050446037304665981504811220721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94666710499785960216370160095551086769255412685300783665132301146674573769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16965610577215056540933193785679815995604721 : Int) * (4118933184359155945561 : Int) * (94666710499785960216370160095551086769255412685300783665132301146674573769 : Int) = (69880216399405790599765362844944117218737766969055570190750593481 : Int) * 20771356404032815643050446037304665981504811220721 * 4557560356597904194457689 := rfl
  have hBridge15 : (q11EdgeS003G013082F01LogP2 * (q11EdgeS003G013082F01LogY ^ 2)) = N3.frac (69880216399405790599765362844944117218737766969055570190750593481) (94666710499785960216370160095551086769255412685300783665132301146674573769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94666710499785960216370160095551086769255412685300783665132301146674573769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94666710499785960216370160095551086769255412685300783665132301146674573769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69880216399405790599765362844944117218737766969055570190750593481 : Int) * 94666710499785960216370160095551086769255412685300783665132301146674573769 = (69880216399405790599765362844944117218737766969055570190750593481 : Int) * 94666710499785960216370160095551086769255412685300783665132301146674573769 := rfl
  have hBridge19 : (q11EdgeS003G013082F01LogP2 * (q11EdgeS003G013082F01LogY ^ 2)) = q11EdgeS003G013082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 2 q11EdgeS003G013082F01LogP2 q11EdgeS003G013082F01LogP3 q11EdgeS003G013082F01LogP2_exact hBridge19
theorem q11EdgeS003G013082F01LogP4_exact : (q11EdgeS003G013082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F01LogP4 := by
  have hBridge1 : q11EdgeS003G013082F01LogP4 = N3.frac (287831942257711403980064701197238465235156936410802273361396655695598008041990477487841) (431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841) := rfl
  have hBridge2 : q11EdgeS003G013082F01LogP3 = N3.frac (69880216399405790599765362844944117218737766969055570190750593481) (94666710499785960216370160095551086769255412685300783665132301146674573769) := rfl
  have hBridge3 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt4 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge8 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge10 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge9.trans hBridge8
  have hInt11 : (94666710499785960216370160095551086769255412685300783665132301146674573769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69880216399405790599765362844944117218737766969055570190750593481 : Int) * (4118933184359155945561 : Int) * (431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841 : Int) = (287831942257711403980064701197238465235156936410802273361396655695598008041990477487841 : Int) * 94666710499785960216370160095551086769255412685300783665132301146674573769 * 4557560356597904194457689 := rfl
  have hBridge15 : (q11EdgeS003G013082F01LogP3 * (q11EdgeS003G013082F01LogY ^ 2)) = N3.frac (287831942257711403980064701197238465235156936410802273361396655695598008041990477487841) (431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (287831942257711403980064701197238465235156936410802273361396655695598008041990477487841 : Int) * 431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841 = (287831942257711403980064701197238465235156936410802273361396655695598008041990477487841 : Int) * 431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841 := rfl
  have hBridge19 : (q11EdgeS003G013082F01LogP3 * (q11EdgeS003G013082F01LogY ^ 2)) = q11EdgeS003G013082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 3 q11EdgeS003G013082F01LogP3 q11EdgeS003G013082F01LogP4 q11EdgeS003G013082F01LogP3_exact hBridge19
theorem q11EdgeS003G013082F01LogP5_exact : (q11EdgeS003G013082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F01LogP5 := by
  have hBridge1 : q11EdgeS003G013082F01LogP5 = N3.frac (1185560538483835935132945664668663040170771378573764555527745549754942055800389101900342423550447418235423801) (1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449) := rfl
  have hBridge2 : q11EdgeS003G013082F01LogP4 = N3.frac (287831942257711403980064701197238465235156936410802273361396655695598008041990477487841) (431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841) := rfl
  have hBridge3 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt4 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge8 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge10 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge9.trans hBridge8
  have hInt11 : (431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (287831942257711403980064701197238465235156936410802273361396655695598008041990477487841 : Int) * (4118933184359155945561 : Int) * (1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449 : Int) = (1185560538483835935132945664668663040170771378573764555527745549754942055800389101900342423550447418235423801 : Int) * 431449246863355062050855597650478207555326266217514758422015236482529303438170376353167826179759841 * 4557560356597904194457689 := rfl
  have hBridge15 : (q11EdgeS003G013082F01LogP4 * (q11EdgeS003G013082F01LogY ^ 2)) = N3.frac (1185560538483835935132945664668663040170771378573764555527745549754942055800389101900342423550447418235423801) (1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1185560538483835935132945664668663040170771378573764555527745549754942055800389101900342423550447418235423801 : Int) * 1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449 = (1185560538483835935132945664668663040170771378573764555527745549754942055800389101900342423550447418235423801 : Int) * 1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449 := rfl
  have hBridge19 : (q11EdgeS003G013082F01LogP4 * (q11EdgeS003G013082F01LogY ^ 2)) = q11EdgeS003G013082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 4 q11EdgeS003G013082F01LogP4 q11EdgeS003G013082F01LogP5 q11EdgeS003G013082F01LogP4_exact hBridge19
theorem q11EdgeS003G013082F01LogP6_exact : (q11EdgeS003G013082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F01LogP6 := by
  have hBridge1 : q11EdgeS003G013082F01LogP6 = N3.frac (4883244644027781997049731774469756321511024562043131740952657682121908243926248337813031841889658034136957115523267253353719697361) (8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361) := rfl
  have hBridge2 : q11EdgeS003G013082F01LogP5 = N3.frac (1185560538483835935132945664668663040170771378573764555527745549754942055800389101900342423550447418235423801) (1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449) := rfl
  have hBridge3 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hInt4 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge8 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge10 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge9.trans hBridge8
  have hInt11 : (1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1185560538483835935132945664668663040170771378573764555527745549754942055800389101900342423550447418235423801 : Int) * (4118933184359155945561 : Int) * (8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361 : Int) = (4883244644027781997049731774469756321511024562043131740952657682121908243926248337813031841889658034136957115523267253353719697361 : Int) * 1966355983388449694350110438591485141314686181594429117776696073196988284050319614264830581681002610783909832043061255867449 * 4557560356597904194457689 := rfl
  have hBridge15 : (q11EdgeS003G013082F01LogP5 * (q11EdgeS003G013082F01LogY ^ 2)) = N3.frac (4883244644027781997049731774469756321511024562043131740952657682121908243926248337813031841889658034136957115523267253353719697361) (8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4883244644027781997049731774469756321511024562043131740952657682121908243926248337813031841889658034136957115523267253353719697361 : Int) * 8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361 = (4883244644027781997049731774469756321511024562043131740952657682121908243926248337813031841889658034136957115523267253353719697361 : Int) * 8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361 := rfl
  have hBridge19 : (q11EdgeS003G013082F01LogP5 * (q11EdgeS003G013082F01LogY ^ 2)) = q11EdgeS003G013082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01LogY ^ 2) 5 q11EdgeS003G013082F01LogP5 q11EdgeS003G013082F01LogP6 q11EdgeS003G013082F01LogP5_exact hBridge19
def q11EdgeS003G013082F01LogPositive : QI := ⟨((2982365314231 : Rat) / 1099511627776), ((2982365314233 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082F01LogPositive_exact : logPos q11EdgeS003G013082F01LogArgument q11EdgeS003G013082F01LogK = q11EdgeS003G013082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082F01LogArgument q11EdgeS003G013082F01LogK q11EdgeS003G013082F01LogDown q11EdgeS003G013082F01LogUp q11EdgeS003G013082F01LogY q11EdgeS003G013082F01LogH0 q11EdgeS003G013082F01LogP6 q11EdgeS003G013082F01LogPositive
    q11EdgeS003G013082F01LogDown_exact q11EdgeS003G013082F01LogUp_exact q11EdgeS003G013082F01LogY_exact q11EdgeS003G013082F01LogH0_exact q11EdgeS003G013082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F01LogDown = N3.frac (1035332712357) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082F01LogUp = N3.frac (517666356179) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G013082F01LogY = N3.frac (-64178915419) (2134844340133) := rfl
  have hBridge7 : q11EdgeS003G013082F01LogH0 = N3.frac (6815477158938825614192079458920480676655364623734230438583601008015572202722661005865456909137605369066213328025406415840917772) (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785) := rfl
  have hBridge8 : q11EdgeS003G013082F01LogP6 = N3.frac (4883244644027781997049731774469756321511024562043131740952657682121908243926248337813031841889658034136957115523267253353719697361) (8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1035332712357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035332712356 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2134844340133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2134844340132 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-64178915419 : Int) * 1 < (0 : Int) * 2134844340133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64178915418 rfl
  have hBridge16 : q11EdgeS003G013082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082F01LogY) = N3.frac (64178915419) (2134844340133) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-64178915419) (2134844340133))
  have hInt18 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-64178915419 : Int) * (6815477158938825614192079458920480676655364623734230438583601008015572202722661005865456909137605369066213328025406415840917772 : Int) * (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 : Int) = (-437409932123661308888424193613784814393888533999243935252912203253874549433425182210048621865331543213500784189953060645354203448521926468 : Int) * 2134844340133 * 6813423482440978190923132669719496014655387619224696893096251893627564404234357463427637965524674046366247568029207251580710785 := rfl
  have hBridge22 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0) = N3.frac (-437409932123661308888424193613784814393888533999243935252912203253874549433425182210048621865331543213500784189953060645354203448521926468) (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-437409932123661308888424193613784814393888533999243935252912203253874549433425182210048621865331543213500784189953060645354203448521926468 : Int) * (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 : Int) = (-874819864247322617776848387227569628787777067998487870505824406507749098866850364420097243730663086427001568379906121290708406897043852936 : Int) * 1 * 14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) = N3.frac (-874819864247322617776848387227569628787777067998487870505824406507749098866850364420097243730663086427001568379906121290708406897043852936) (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19132018283646554288218972217523311119007003421338425336107351116208125398284861517127593212682438175473604913472844874517563199277014504049310650504783347833013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64178915419 : Int) * (4883244644027781997049731774469756321511024562043131740952657682121908243926248337813031841889658034136957115523267253353719697361 : Int) * (19132018283646554288218972217523311119007003421338425336107351116208125398284861517127593212682438175473604913472844874517563199277014504049310650504783347833013 : Int) = (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259 : Int) * 2134844340133 * 8961786076850285365535308426237350446973307577025018802243457064185647188098112315350609719273868502661032608409720184844516773851855528317822865361 := rfl
  have hBridge32 : ((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) = N3.frac (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259) (19132018283646554288218972217523311119007003421338425336107351116208125398284861517127593212682438175473604913472844874517563199277014504049310650504783347833013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2134844340133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-64178915419 : Int) * (-64178915419 : Int) * (4557560356597904194457689 : Int) = (4118933184359155945561 : Int) * 2134844340133 * 2134844340133 := rfl
  have hBridge37 : (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) = N3.frac (4118933184359155945561) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082F01LogY ^ 2) = (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogY) := pow_two q11EdgeS003G013082F01LogY
  have hBridge39 : (q11EdgeS003G013082F01LogY ^ 2) = N3.frac (4118933184359155945561) (4557560356597904194457689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4557560356597904194457689 - (4118933184359155945561 : Int) * 1) * (4557560356597904194457689 : Int) = (4553441423413545038512128 : Int) * 1 * 4557560356597904194457689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2)) = N3.frac (4553441423413545038512128) (4557560356597904194457689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19132018283646554288218972217523311119007003421338425336107351116208125398284861517127593212682438175473604913472844874517563199277014504049310650504783347833013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4557560356597904194457689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19114727562553152777062942396787133516907395065685105385429238883455999730109188347447981683837285626659567580179210216816665281895583842763949328695145609035776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4553441423413545038512128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259 : Int) * 4557560356597904194457689 * (19114727562553152777062942396787133516907395065685105385429238883455999730109188347447981683837285626659567580179210216816665281895583842763949328695145609035776 : Int) = (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259 : Int) * 19132018283646554288218972217523311119007003421338425336107351116208125398284861517127593212682438175473604913472844874517563199277014504049310650504783347833013 * (4553441423413545038512128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))) = N3.frac (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259) (19114727562553152777062942396787133516907395065685105385429238883455999730109188347447981683837285626659567580179210216816665281895583842763949328695145609035776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19114727562553152777062942396787133516907395065685105385429238883455999730109188347447981683837285626659567580179210216816665281895583842763949328695145609035776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259 : Int) * (9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888 : Int) = (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259 : Int) * 1 * 19114727562553152777062942396787133516907395065685105385429238883455999730109188347447981683837285626659567580179210216816665281895583842763949328695145609035776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2)))) = N3.frac (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259) (9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G013082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G013082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G013082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((517666356179 : Int) * 1099511627776 - (1035332712357 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G013082F01LogUp - q11EdgeS003G013082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1035332712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1035332712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1035332712357 : Int) = (1 : Int) * 1099511627776 * (1035332712357 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082F01LogUp - q11EdgeS003G013082F01LogDown) / q11EdgeS003G013082F01LogDown) = N3.frac (1) (1035332712357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-874819864247322617776848387227569628787777067998487870505824406507749098866850364420097243730663086427001568379906121290708406897043852936 : Int) * 9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888 - (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259 : Int) * 14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405) * (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) = (-663906834648128823542183759717275196629437481961427673967070217732720199794545135578853411748769456832159138773491650853749441039007260609317871928166244782262113 : Int) * 14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 * 9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) = N3.frac (-663906834648128823542183759717275196629437481961427673967070217732720199794545135578853411748769456832159138773491650853749441039007260609317871928166244782262113) (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-663906834648128823542183759717275196629437481961427673967070217732720199794545135578853411748769456832159138773491650853749441039007260609317871928166244782262113 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640) * (1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 : Int) = (2855493664739643872389687045268668174288871609942993249118827356952785483168275025423259809087622784042065560086268790821616622588231835980253931318581719312947667824858648559727 : Int) * 11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) + ((q11EdgeS003G013082F01LogK : Rat) * L2.lo)) = N3.frac (2855493664739643872389687045268668174288871609942993249118827356952785483168275025423259809087622784042065560086268790821616622588231835980253931318581719312947667824858648559727) (1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-874819864247322617776848387227569628787777067998487870505824406507749098866850364420097243730663086427001568379906121290708406897043852936 : Int) * 9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888 + (313401344979343784274825643090331274531796615643397669832474835864162537633821512546491910016590144103709585379197980979520820545965896509259 : Int) * 14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405) * (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) = (-663906834648128822818226652814991054954590246422762429798620035596471582481528264732637949814641762849762826635168417974180298813059924546624776466985023845873823 : Int) * 14545598558418396998120339254412532099612304279357085903799003117106889438217656130098419452905341367644662835812628982271921036994441434405 * 9557363781276576388531471198393566758453697532842552692714619441727999865054594173723990841918642813329783790089605108408332640947791921381974664347572804517888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) = N3.frac (-663906834648128822818226652814991054954590246422762429798620035596471582481528264732637949814641762849762826635168417974180298813059924546624776466985023845873823) (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1035332712357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-663906834648128822818226652814991054954590246422762429798620035596471582481528264732637949814641762849762826635168417974180298813059924546624776466985023845873823 : Int) * 1035332712357 + (1 : Int) * 11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640) * (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) = (-663906834637466786319598085674012464137288597516456712694143955491907645108450735427305444964116470849930309795445795778338274866369421782595245656180662592518303 : Int) * 11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 * 1035332712357 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) + ((q11EdgeS003G013082F01LogUp - q11EdgeS003G013082F01LogDown) / q11EdgeS003G013082F01LogDown)) = N3.frac (-663906834637466786319598085674012464137288597516456712694143955491907645108450735427305444964116470849930309795445795778338274866369421782595245656180662592518303) (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-663906834637466786319598085674012464137288597516456712694143955491907645108450735427305444964116470849930309795445795778338274866369421782595245656180662592518303 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640) * (1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 : Int) = (2855493664740660683499872734690585185111850991636027348668786763313654428111363169913724146070464772707153609657087690441004703879702536666476877778653700825639979393050728710033 : Int) * 11038755167374445728753849234144569606014020650433148360085385455195839844138056270651209422416032449395900277553493900211624200294699669196180737321446589218160640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) + ((q11EdgeS003G013082F01LogUp - q11EdgeS003G013082F01LogDown) / q11EdgeS003G013082F01LogDown)) + ((q11EdgeS003G013082F01LogK : Rat) * L2.hi)) = N3.frac (2855493664740660683499872734690585185111850991636027348668786763313654428111363169913724146070464772707153609657087690441004703879702536666476877778653700825639979393050728710033) (1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2982365314231 : Int) * 1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 ≤ (2855493664739643872389687045268668174288871609942993249118827356952785483168275025423259809087622784042065560086268790821616622588231835980253931318581719312947667824858648559727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356000620717847130817098458767623578016153777706912615714603076868388497699848920903587392918545329089480240592871196766488757546928467371464041778752768829273955016951728177152 rfl
  have hInt115 : (2855493664739643872389687045268668174288871609942993249118827356952785483168275025423259809087622784042065560086268790821616622588231835980253931318581719312947667824858648559727 : Int) * 1099511627776 < ((2982365314231 : Int)+1) * 1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696737108104331302482333269036996173533950425558577759812338742818104407357872815112801445126196535057315058703841096878571228595678236310117525730082698434726044983048271822847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) + ((q11EdgeS003G013082F01LogK : Rat) * L2.lo))) = N3.frac (2982365314231) 1099511627776 := root129_rdn_cert (2982365314231 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2982365314233 : Int)-1) * 1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 < (2855493664740660683499872734690585185111850991636027348668786763313654428111363169913724146070464772707153609657087690441004703879702536666476877778653700825639979393050728710033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421258530796657767430423751321273177859987130891718162749323381364465021600056450968390094625706150918751451114695012959791187924593843246523857420019598148303226511360532676607 rfl
  have hInt119 : (2855493664740660683499872734690585185111850991636027348668786763313654428111363169913724146070464772707153609657087690441004703879702536666476877778653700825639979393050728710033 : Int) * 1099511627776 ≤ (2982365314233 : Int) * 1052737728822178433299431727804619751550104203265490375526941819686492905057721736016388838044741864146795299296712293645059986142606703681581567508835467264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 631479198025520665869007976483346573690117072373772212777618438322027883457665285047998743419035713228043848182017280685268798218012860435057710088815869115696773488639467323392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) + ((q11EdgeS003G013082F01LogUp - q11EdgeS003G013082F01LogDown) / q11EdgeS003G013082F01LogDown)) + ((q11EdgeS003G013082F01LogK : Rat) * L2.hi))) = N3.frac (2982365314233) 1099511627776 := root129_rup_cert (2982365314233 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082F01LogPositive.lo = N3.frac (2982365314231) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G013082F01LogPositive.hi = N3.frac (2982365314233) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2982365314231 : Int) * 1099511627776 = (2982365314231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) + ((q11EdgeS003G013082F01LogK : Rat) * L2.lo))) = q11EdgeS003G013082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2982365314233 : Int) * 1099511627776 = (2982365314233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082F01LogY * q11EdgeS003G013082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082F01LogY) * q11EdgeS003G013082F01LogP6) / ((1 : Rat) - (q11EdgeS003G013082F01LogY ^ 2))))) + ((q11EdgeS003G013082F01LogUp - q11EdgeS003G013082F01LogDown) / q11EdgeS003G013082F01LogDown)) + ((q11EdgeS003G013082F01LogK : Rat) * L2.hi))) = q11EdgeS003G013082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082F01LogValue : QI := ⟨((2982365314231 : Rat) / 1099511627776), ((2982365314233 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082F01LogValue_exact : logI q11EdgeS003G013082F01LogArgument = q11EdgeS003G013082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082F01LogArgument q11EdgeS003G013082F01LogK q11EdgeS003G013082F01LogPositive q11EdgeS003G013082F01LogValue q11EdgeS003G013082F01LogK_exact q11EdgeS003G013082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F01LogArgument = N3.frac (24173657382035548726974493672637647897534121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (24173657382035548726974493672637647897534121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24173657382035548726974493672637647897534120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F01LogPositive.lo = N3.frac (2982365314231) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G013082F01LogPositive.hi = N3.frac (2982365314233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082F01LogValue.lo = N3.frac (2982365314231) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G013082F01LogValue.hi = N3.frac (2982365314233) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2982365314231 : Int) * 1099511627776 = (2982365314231 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G013082F01LogPositive.lo = q11EdgeS003G013082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2982365314233 : Int) * 1099511627776 = (2982365314233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082F01LogPositive.hi = q11EdgeS003G013082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082F01AtanMagnitude : Rat := ((4905531284402468702989 : Rat) / 330787242475000000000)
def q11EdgeS003G013082F01AtanReduced : Rat := ((330787242475000000000 : Rat) / 4905531284402468702989)
def q11EdgeS003G013082F01AtanRatio : Rat := ((330787242475000000000 : Rat) / 4905531284402468702989)
def q11EdgeS003G013082F01AtanDown : Rat := ((37070849041 : Rat) / 549755813888)
def q11EdgeS003G013082F01AtanUp : Rat := ((74141698083 : Rat) / 1099511627776)
def q11EdgeS003G013082F01AtanIndex : Nat := 0
theorem q11EdgeS003G013082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082F01AtanArgument = q11EdgeS003G013082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082F01AtanArgument = N3.frac (4905531284402468702989) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (4905531284402468702989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4905531284402468702989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082F01AtanMagnitude = N3.frac (4905531284402468702989) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4905531284402468702989 : Int) * 330787242475000000000 = (4905531284402468702989 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082F01AtanArgument = q11EdgeS003G013082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082F01AtanMagnitude = q11EdgeS003G013082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G013082F01AtanMagnitude = N3.frac (4905531284402468702989) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (4905531284402468702989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4574744041927468702988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (4905531284402468702989 : Int) = (330787242475000000000 : Int) * 1 * (4905531284402468702989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082F01AtanMagnitude) = N3.frac (330787242475000000000) (4905531284402468702989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082F01AtanReduced = N3.frac (330787242475000000000) (4905531284402468702989) := rfl
  have hInt14 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 4905531284402468702989 = (330787242475000000000 : Int) * 4905531284402468702989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082F01AtanMagnitude) = q11EdgeS003G013082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082F01AtanIndex_exact : atIdx q11EdgeS003G013082F01AtanReduced = q11EdgeS003G013082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G013082F01AtanReduced = N3.frac (330787242475000000000) (4905531284402468702989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4905531284402468702989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4905531284402468702988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (330787242475000000000 : Int) * 8 < (1 : Int) * 4905531284402468702989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259233344602468702988 rfl
  have hBridge13 : q11EdgeS003G013082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G013082F01AtanIndex]
theorem q11EdgeS003G013082F01AtanRatio_exact : (q11EdgeS003G013082F01AtanReduced - (q11EdgeS003G013082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082F01AtanReduced * ((q11EdgeS003G013082F01AtanIndex : Rat) / 4)) = q11EdgeS003G013082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G013082F01AtanReduced = N3.frac (330787242475000000000) (4905531284402468702989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G013082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G013082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G013082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 1 - (0 : Int) * 4905531284402468702989) * (4905531284402468702989 : Int) = (330787242475000000000 : Int) * 4905531284402468702989 * 1 := rfl
  have hBridge16 : (q11EdgeS003G013082F01AtanReduced - ((q11EdgeS003G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (330787242475000000000) (4905531284402468702989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4905531284402468702989 * 1 := rfl
  have hBridge22 : (q11EdgeS003G013082F01AtanReduced * ((q11EdgeS003G013082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082F01AtanReduced * ((q11EdgeS003G013082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (330787242475000000000 : Int) * 1 * (4905531284402468702989 : Int) = (330787242475000000000 : Int) * 4905531284402468702989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F01AtanReduced - ((q11EdgeS003G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F01AtanReduced * ((q11EdgeS003G013082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (330787242475000000000) (4905531284402468702989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082F01AtanRatio = N3.frac (330787242475000000000) (4905531284402468702989) := rfl
  have hInt35 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4905531284402468702989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (330787242475000000000 : Int) * 4905531284402468702989 = (330787242475000000000 : Int) * 4905531284402468702989 := rfl
  have hBridge38 : ((q11EdgeS003G013082F01AtanReduced - ((q11EdgeS003G013082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082F01AtanReduced * ((q11EdgeS003G013082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082F01AtanDown_exact : rdn q11EdgeS003G013082F01AtanRatio = q11EdgeS003G013082F01AtanDown := by
  have hBridge1 : q11EdgeS003G013082F01AtanRatio = N3.frac (330787242475000000000) (4905531284402468702989) := rfl
  have hInt2 : 0 < (4905531284402468702989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74141698082 : Int) * 4905531284402468702989 ≤ (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1248146633135431032902 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 < ((74141698082 : Int)+1) * 4905531284402468702989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3657384651267037670086 rfl
  have hBridge5 : (rdn q11EdgeS003G013082F01AtanRatio) = N3.frac (74141698082) 1099511627776 := root129_rdn_cert (74141698082 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74141698082 : Int) * 549755813888 = (37070849041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082F01AtanRatio) = q11EdgeS003G013082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082F01AtanUp_exact : rup q11EdgeS003G013082F01AtanRatio = q11EdgeS003G013082F01AtanUp := by
  have hBridge1 : q11EdgeS003G013082F01AtanRatio = N3.frac (330787242475000000000) (4905531284402468702989) := rfl
  have hInt2 : 0 < (4905531284402468702989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74141698083 : Int)-1) * 4905531284402468702989 < (330787242475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248146633135431032901 rfl
  have hInt4 : (330787242475000000000 : Int) * 1099511627776 ≤ (74141698083 : Int) * 4905531284402468702989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3657384651267037670087 rfl
  have hBridge5 : (rup q11EdgeS003G013082F01AtanRatio) = N3.frac (74141698083) 1099511627776 := root129_rup_cert (74141698083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082F01AtanUp = N3.frac (74141698083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74141698083 : Int) * 1099511627776 = (74141698083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082F01AtanRatio) = q11EdgeS003G013082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082F01AtanH0 : Rat := ((8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G013082F01AtanH1 : Rat := ((9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G013082F01AtanH2 : Rat := ((19069722905784903477523011097276255107925232420893566902621473357330500517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G013082F01AtanH3 : Rat := ((9011179108730490657825443075941902216869715130879 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G013082F01AtanH4 : Rat := ((3312177773302644734864855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G013082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082F01AtanP1 : Rat := ((1374247848620610619681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G013082F01AtanP2 : Rat := ((1888557149438376721470278934236834824541761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G013082F01AtanP3 : Rat := ((2595345599612762240909760119569098726758614947655231201072998241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G013082F01AtanP4 : Rat := ((3566648106694807183767928294481181049554405622788166243186605537241274718463632981121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G013082F01AtanP5 : Rat := ((4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G013082F01AtanP6 : Rat := ((6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G013082F01AtanH6_exact : hsum (-q11EdgeS003G013082F01AtanDown ^ 2) 6 0 = q11EdgeS003G013082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge8 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (-1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082F01AtanH5_exact : hsum (-q11EdgeS003G013082F01AtanDown ^ 2) 5 1 = q11EdgeS003G013082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge8 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (-1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1374247848620610619681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH6)) = q11EdgeS003G013082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F01AtanDown ^ 2) 5 0 q11EdgeS003G013082F01AtanH6 q11EdgeS003G013082F01AtanH5 q11EdgeS003G013082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b6d20e5e4a1f476 : q11EdgeS003G013082F01AtanH4 = N3.frac (3312177773302644734864855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanH4_exact : hsum (-q11EdgeS003G013082F01AtanDown ^ 2) 4 2 = q11EdgeS003G013082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge8 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (-1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F01AtanH4 = N3.frac (3312177773302644734864855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b6d20e5e4a1f476
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1374247848620610619681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1374247848620610619681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH5) = N3.frac (-1374247848620610619681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1374247848620610619681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312177773302644734864855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH5)) = N3.frac (3312177773302644734864855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312177773302644734864855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312177773302644734864855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH5)) = q11EdgeS003G013082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F01AtanDown ^ 2) 4 1 q11EdgeS003G013082F01AtanH5 q11EdgeS003G013082F01AtanH4 q11EdgeS003G013082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72243519031262f2 : q11EdgeS003G013082F01AtanH3 = N3.frac (9011179108730490657825443075941902216869715130879) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanH3_exact : hsum (-q11EdgeS003G013082F01AtanDown ^ 2) 3 3 = q11EdgeS003G013082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge8 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (-1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F01AtanH3 = N3.frac (9011179108730490657825443075941902216869715130879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_72243519031262f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F01AtanH4 = N3.frac (3312177773302644734864855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b6d20e5e4a1f476
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1374247848620610619681 : Int) * (3312177773302644734864855 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4551753179210164079979546641442709607338211255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH4) = N3.frac (-4551753179210164079979546641442709607338211255) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4551753179210164079979546641442709607338211255 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9011179108730490657825443075941902216869715130879 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH4)) = N3.frac (9011179108730490657825443075941902216869715130879) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9011179108730490657825443075941902216869715130879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9011179108730490657825443075941902216869715130879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH4)) = q11EdgeS003G013082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F01AtanDown ^ 2) 3 2 q11EdgeS003G013082F01AtanH4 q11EdgeS003G013082F01AtanH3 q11EdgeS003G013082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_240d0221251007dd : q11EdgeS003G013082F01AtanH2 = N3.frac (19069722905784903477523011097276255107925232420893566902621473357330500517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanH2_exact : hsum (-q11EdgeS003G013082F01AtanDown ^ 2) 2 4 = q11EdgeS003G013082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge8 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (-1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F01AtanH2 = N3.frac (19069722905784903477523011097276255107925232420893566902621473357330500517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_240d0221251007dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F01AtanH3 = N3.frac (9011179108730490657825443075941902216869715130879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_72243519031262f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1374247848620610619681 : Int) * (9011179108730490657825443075941902216869715130879 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12383593503707868249226430591131889253848329992548925657808758208229599 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH3) = N3.frac (-12383593503707868249226430591131889253848329992548925657808758208229599) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12383593503707868249226430591131889253848329992548925657808758208229599 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19069722905784903477523011097276255107925232420893566902621473357330500517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH3)) = N3.frac (19069722905784903477523011097276255107925232420893566902621473357330500517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19069722905784903477523011097276255107925232420893566902621473357330500517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19069722905784903477523011097276255107925232420893566902621473357330500517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH3)) = q11EdgeS003G013082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F01AtanDown ^ 2) 2 3 q11EdgeS003G013082F01AtanH3 q11EdgeS003G013082F01AtanH2 q11EdgeS003G013082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5b011607e1ab917 : q11EdgeS003G013082F01AtanH1 = N3.frac (9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanH1_exact : hsum (-q11EdgeS003G013082F01AtanDown ^ 2) 1 5 = q11EdgeS003G013082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge8 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (-1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F01AtanH1 = N3.frac (9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5b011607e1ab917
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F01AtanH2 = N3.frac (19069722905784903477523011097276255107925232420893566902621473357330500517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_240d0221251007dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1374247848620610619681 : Int) * (19069722905784903477523011097276255107925232420893566902621473357330500517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-26206525677066082904577843297792340015582914853089334579918293687083119723920250885777260875077 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH2) = N3.frac (-26206525677066082904577843297792340015582914853089334579918293687083119723920250885777260875077) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-26206525677066082904577843297792340015582914853089334579918293687083119723920250885777260875077 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH2)) = N3.frac (9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH2)) = q11EdgeS003G013082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F01AtanDown ^ 2) 1 4 q11EdgeS003G013082F01AtanH2 q11EdgeS003G013082F01AtanH1 q11EdgeS003G013082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1413e97a01cf0459 : q11EdgeS003G013082F01AtanH0 = N3.frac (8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanH0_exact : hsum (-q11EdgeS003G013082F01AtanDown ^ 2) 0 6 = q11EdgeS003G013082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge8 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (-1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082F01AtanH0 = N3.frac (8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1413e97a01cf0459
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082F01AtanH1 = N3.frac (9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5b011607e1ab917
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1374247848620610619681 : Int) * (9610766234044227452901086495084366614539587879373215154829585835354572283700454105663133717295803 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-13207574820730887502091258151037408929386563279060326213689712876079432903067775674674372282226695719909257367410498843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH1) = N3.frac (-13207574820730887502091258151037408929386563279060326213689712876079432903067775674674372282226695719909257367410498843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-13207574820730887502091258151037408929386563279060326213689712876079432903067775674674372282226695719909257367410498843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH1)) = N3.frac (8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082F01AtanDown ^ 2)) * q11EdgeS003G013082F01AtanH1)) = q11EdgeS003G013082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082F01AtanDown ^ 2) 0 5 q11EdgeS003G013082F01AtanH1 q11EdgeS003G013082F01AtanH0 q11EdgeS003G013082F01AtanH1_exact hBridge33
theorem q11EdgeS003G013082F01AtanP0_exact : (q11EdgeS003G013082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_919e5a7baec6cc91 : q11EdgeS003G013082F01AtanP1 = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanP1_exact : (q11EdgeS003G013082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G013082F01AtanP1 = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_919e5a7baec6cc91
  have hBridge2 : q11EdgeS003G013082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge10 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1374247848620610619681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F01AtanP0 * (q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1374247848620610619681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1374247848620610619681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F01AtanP0 * (q11EdgeS003G013082F01AtanDown ^ 2)) = q11EdgeS003G013082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01AtanDown ^ 2) 0 q11EdgeS003G013082F01AtanP0 q11EdgeS003G013082F01AtanP1 q11EdgeS003G013082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_99ee3f59bcc18f9e : q11EdgeS003G013082F01AtanP2 = N3.frac (1888557149438376721470278934236834824541761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanP2_exact : (q11EdgeS003G013082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G013082F01AtanP2 = N3.frac (1888557149438376721470278934236834824541761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99ee3f59bcc18f9e
  have hBridge2 : q11EdgeS003G013082F01AtanP1 = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_919e5a7baec6cc91
  have hBridge3 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge10 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1374247848620610619681 : Int) * (1374247848620610619681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1888557149438376721470278934236834824541761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F01AtanP1 * (q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (1888557149438376721470278934236834824541761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1888557149438376721470278934236834824541761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1888557149438376721470278934236834824541761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F01AtanP1 * (q11EdgeS003G013082F01AtanDown ^ 2)) = q11EdgeS003G013082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01AtanDown ^ 2) 1 q11EdgeS003G013082F01AtanP1 q11EdgeS003G013082F01AtanP2 q11EdgeS003G013082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc77c7338dae1a03 : q11EdgeS003G013082F01AtanP3 = N3.frac (2595345599612762240909760119569098726758614947655231201072998241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanP3_exact : (q11EdgeS003G013082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G013082F01AtanP3 = N3.frac (2595345599612762240909760119569098726758614947655231201072998241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bc77c7338dae1a03
  have hBridge2 : q11EdgeS003G013082F01AtanP2 = N3.frac (1888557149438376721470278934236834824541761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99ee3f59bcc18f9e
  have hBridge3 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge10 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1888557149438376721470278934236834824541761 : Int) * (1374247848620610619681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2595345599612762240909760119569098726758614947655231201072998241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F01AtanP2 * (q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (2595345599612762240909760119569098726758614947655231201072998241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2595345599612762240909760119569098726758614947655231201072998241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2595345599612762240909760119569098726758614947655231201072998241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F01AtanP2 * (q11EdgeS003G013082F01AtanDown ^ 2)) = q11EdgeS003G013082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01AtanDown ^ 2) 2 q11EdgeS003G013082F01AtanP2 q11EdgeS003G013082F01AtanP3 q11EdgeS003G013082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_667fb7f82881c242 : q11EdgeS003G013082F01AtanP4 = N3.frac (3566648106694807183767928294481181049554405622788166243186605537241274718463632981121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanP4_exact : (q11EdgeS003G013082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G013082F01AtanP4 = N3.frac (3566648106694807183767928294481181049554405622788166243186605537241274718463632981121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_667fb7f82881c242
  have hBridge2 : q11EdgeS003G013082F01AtanP3 = N3.frac (2595345599612762240909760119569098726758614947655231201072998241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bc77c7338dae1a03
  have hBridge3 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge10 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2595345599612762240909760119569098726758614947655231201072998241 : Int) * (1374247848620610619681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3566648106694807183767928294481181049554405622788166243186605537241274718463632981121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F01AtanP3 * (q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (3566648106694807183767928294481181049554405622788166243186605537241274718463632981121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3566648106694807183767928294481181049554405622788166243186605537241274718463632981121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3566648106694807183767928294481181049554405622788166243186605537241274718463632981121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F01AtanP3 * (q11EdgeS003G013082F01AtanDown ^ 2)) = q11EdgeS003G013082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01AtanDown ^ 2) 3 q11EdgeS003G013082F01AtanP3 q11EdgeS003G013082F01AtanP4 q11EdgeS003G013082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_608cea2bc6b19440 : q11EdgeS003G013082F01AtanP5 = N3.frac (4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanP5_exact : (q11EdgeS003G013082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G013082F01AtanP5 = N3.frac (4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_608cea2bc6b19440
  have hBridge2 : q11EdgeS003G013082F01AtanP4 = N3.frac (3566648106694807183767928294481181049554405622788166243186605537241274718463632981121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_667fb7f82881c242
  have hBridge3 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge10 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3566648106694807183767928294481181049554405622788166243186605537241274718463632981121 : Int) * (1374247848620610619681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F01AtanP4 * (q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F01AtanP4 * (q11EdgeS003G013082F01AtanDown ^ 2)) = q11EdgeS003G013082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01AtanDown ^ 2) 4 q11EdgeS003G013082F01AtanP4 q11EdgeS003G013082F01AtanP5 q11EdgeS003G013082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4f9995a02ebd070 : q11EdgeS003G013082F01AtanP6 = N3.frac (6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanP6_exact : (q11EdgeS003G013082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G013082F01AtanP6 = N3.frac (6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a4f9995a02ebd070
  have hBridge2 : q11EdgeS003G013082F01AtanP5 = N3.frac (4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_608cea2bc6b19440
  have hBridge3 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37070849041 : Int) * (37070849041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1374247848620610619681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082F01AtanDown ^ 2) = (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanDown) := pow_two q11EdgeS003G013082F01AtanDown
  have hBridge10 : (q11EdgeS003G013082F01AtanDown ^ 2) = N3.frac (1374247848620610619681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4901458487412112856747945681172097757180062509592450862047631909156390645211666916803432954284053184042401 : Int) * (1374247848620610619681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082F01AtanP5 * (q11EdgeS003G013082F01AtanDown ^ 2)) = N3.frac (6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082F01AtanP5 * (q11EdgeS003G013082F01AtanDown ^ 2)) = q11EdgeS003G013082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082F01AtanDown ^ 2) 5 q11EdgeS003G013082F01AtanP5 q11EdgeS003G013082F01AtanP6 q11EdgeS003G013082F01AtanP5_exact hBridge19
def q11EdgeS003G013082F01AtanSeries : QI := ⟨((1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Rat) / (45045 * 2 ^ 507)), ((1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G013082F01AtanShifted : QI := ⟨((1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Rat) / (45045 * 2 ^ 507)), ((1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G013082F01AtanPositive : QI := ⟨((541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971 : Rat) / (859165191650390625 * 2 ^ 507)), ((541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G013082F01AtanValue : QI := ⟨((1653079196725 : Rat) / 1099511627776), ((1653079196727 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aafed9041b3c5052 : q11EdgeS003G013082F01AtanSeries.lo = N3.frac (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8153ab8ccbfc043c : q11EdgeS003G013082F01AtanSeries.hi = N3.frac (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanSeries_exact : atser q11EdgeS003G013082F01AtanRatio = q11EdgeS003G013082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082F01AtanRatio q11EdgeS003G013082F01AtanDown q11EdgeS003G013082F01AtanUp q11EdgeS003G013082F01AtanH0 q11EdgeS003G013082F01AtanP6 q11EdgeS003G013082F01AtanSeries
    q11EdgeS003G013082F01AtanDown_exact q11EdgeS003G013082F01AtanUp_exact q11EdgeS003G013082F01AtanH0_exact q11EdgeS003G013082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F01AtanDown = N3.frac (37070849041) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082F01AtanUp = N3.frac (74141698083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082F01AtanH0 = N3.frac (8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1413e97a01cf0459
  have hBridge7 : q11EdgeS003G013082F01AtanP6 = N3.frac (6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a4f9995a02ebd070
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37070849041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37070849041 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G013082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (37070849041 : Int) * (8724581319291708822612908674456810388485096417339357126870523832449451827144153649512553312401052196785368565763029017317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (323427637033391558806010984648707830585891573965517242918204673745326405947262546086789087078483919236591823578947929679861081842997 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanH0) = N3.frac (323427637033391558806010984648707830585891573965517242918204673745326405947262546086789087078483919236591823578947929679861081842997) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37070849041 : Int) * (6735818781429328371732524928823499212066270695803133815391189960909224823309601461176036797085487666314180305247963625189094081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (249702521213899206278514763266185209023891166651960005925089165402220564529240133773129882431417262049800358973502559622044011756297626321 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanP6) = N3.frac (249702521213899206278514763266185209023891166651960005925089165402220564529240133773129882431417262049800358973502559622044011756297626321) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (249702521213899206278514763266185209023891166651960005925089165402220564529240133773129882431417262049800358973502559622044011756297626321 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (249702521213899206278514763266185209023891166651960005925089165402220564529240133773129882431417262049800358973502559622044011756297626321 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanP6) / (13 : Rat)) = N3.frac (249702521213899206278514763266185209023891166651960005925089165402220564529240133773129882431417262049800358973502559622044011756297626321) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((323427637033391558806010984648707830585891573965517242918204673745326405947262546086789087078483919236591823578947929679861081842997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (249702521213899206278514763266185209023891166651960005925089165402220564529240133773129882431417262049800358973502559622044011756297626321 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanH0) - ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanP6) / (13 : Rat))) = N3.frac (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((323427637033391558806010984648707830585891573965517242918204673745326405947262546086789087078483919236591823578947929679861081842997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (249702521213899206278514763266185209023891166651960005925089165402220564529240133773129882431417262049800358973502559622044011756297626321 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1270750068856501832383034176769825908820737593582280021585185279308610655659966429323481936394264714362781954530248158529611719850948679372933460730899513049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanH0) + ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanP6) / (13 : Rat))) = N3.frac (1270750068856501832383034176769825908820737593582280021585185279308610655659966429323481936394264714362781954530248158529611719850948679372933460730899513049) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((74141698083 : Int) * 549755813888 - (37070849041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G013082F01AtanUp - q11EdgeS003G013082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1270750068856501832383034176769825908820737593582280021585185279308610655659966429323481936394264714362781954530248158529611719850948679372933460730899513049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanH0) + ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F01AtanUp - q11EdgeS003G013082F01AtanDown)) = N3.frac (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G013082F01AtanSeries.lo = N3.frac (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aafed9041b3c5052
  have hBridge52 : q11EdgeS003G013082F01AtanSeries.hi = N3.frac (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8153ab8ccbfc043c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanH0) - ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanP6) / (13 : Rat))) = q11EdgeS003G013082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanH0) + ((q11EdgeS003G013082F01AtanDown * q11EdgeS003G013082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G013082F01AtanUp - q11EdgeS003G013082F01AtanDown)) = q11EdgeS003G013082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7ceafc51f1bf683a : q11EdgeS003G013082F01AtanShifted.lo = N3.frac (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c715bb7b097b962f : q11EdgeS003G013082F01AtanShifted.hi = N3.frac (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanShifted_exact : atanS q11EdgeS003G013082F01AtanReduced = q11EdgeS003G013082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082F01AtanReduced q11EdgeS003G013082F01AtanRatio q11EdgeS003G013082F01AtanIndex q11EdgeS003G013082F01AtanSeries q11EdgeS003G013082F01AtanShifted
    q11EdgeS003G013082F01AtanIndex_exact q11EdgeS003G013082F01AtanRatio_exact q11EdgeS003G013082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F01AtanSeries.lo = N3.frac (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aafed9041b3c5052
  have hBridge5 : q11EdgeS003G013082F01AtanSeries.hi = N3.frac (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8153ab8ccbfc043c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G013082F01AtanSeries.lo) = N3.frac (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G013082F01AtanSeries.hi) = N3.frac (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G013082F01AtanShifted.lo = N3.frac (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ceafc51f1bf683a
  have hBridge17 : q11EdgeS003G013082F01AtanShifted.hi = N3.frac (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c715bb7b097b962f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G013082F01AtanSeries.lo) = q11EdgeS003G013082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G013082F01AtanSeries.hi) = q11EdgeS003G013082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G013082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_22cb19181b3c761d : q11EdgeS003G013082F01AtanPositive.lo = N3.frac (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8d71aaec600a2e4 : q11EdgeS003G013082F01AtanPositive.hi = N3.frac (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082F01AtanPositive_exact : atanP q11EdgeS003G013082F01AtanMagnitude = q11EdgeS003G013082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082F01AtanMagnitude q11EdgeS003G013082F01AtanReduced q11EdgeS003G013082F01AtanShifted q11EdgeS003G013082F01AtanPositive
    q11EdgeS003G013082F01AtanReduced_exact q11EdgeS003G013082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F01AtanMagnitude = N3.frac (4905531284402468702989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (4905531284402468702989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4574744041927468702988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082F01AtanShifted.lo = N3.frac (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ceafc51f1bf683a
  have hBridge24 : q11EdgeS003G013082F01AtanShifted.hi = N3.frac (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c715bb7b097b962f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1270750068873667257608740215595824938021913518416562932148703788279612941456636945677868696936051724667041597577232338719109249309972782652288141005755694809 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F01AtanShifted.hi) = N3.frac (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1270750068856500101944562164448326398713428158918781486019400381225769594792050191934969748760137666572696704808622153413124033478210498607931989588349108519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F01AtanShifted.lo) = N3.frac (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082F01AtanPositive.lo = N3.frac (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22cb19181b3c761d
  have hBridge46 : q11EdgeS003G013082F01AtanPositive.hi = N3.frac (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8d71aaec600a2e4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082F01AtanShifted.hi) = q11EdgeS003G013082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082F01AtanShifted.lo) = q11EdgeS003G013082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082F01AtanValue_exact : atanI q11EdgeS003G013082F01AtanArgument = q11EdgeS003G013082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082F01AtanArgument q11EdgeS003G013082F01AtanMagnitude q11EdgeS003G013082F01AtanPositive q11EdgeS003G013082F01AtanValue
    q11EdgeS003G013082F01AtanMagnitude_exact q11EdgeS003G013082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F01AtanArgument = N3.frac (4905531284402468702989) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (4905531284402468702989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4905531284402468702989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082F01AtanPositive.lo = N3.frac (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_22cb19181b3c761d
  have hBridge10 : q11EdgeS003G013082F01AtanPositive.hi = N3.frac (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8d71aaec600a2e4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1653079196725 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54071484324719164122334995569976492532362903415531335054538284448132592177252953017035234571761080342368068680195926223196611471643055865980732197530705742201263275114496 rfl
  have hInt13 : (541225573416819931273587410508573247658686837833715497244790221974589100187297461884711206743618089394300551218033211176414187364167867650390714399850300477879728264944971 : Int) * 1099511627776 < ((1653079196725 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 305913574104679543237880165303068438648297841125508346201015572182459074959096083420261887764226109010321605847455302777316550933409208611771180705944494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G013082F01AtanPositive.lo) = N3.frac (1653079196725) 1099511627776 := root129_rdn_cert (1653079196725 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1653079196727 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54107776228782527806641615288320665332192399824271604704514479124366404616865939485226767796798170271451678246014569761230057750292531637861703617955647210190240871350271 rfl
  have hInt17 : (541225573417147368784240829513097761552781717034263381929710085432665761351917721435482324338636574270974511133313652671768967520706619020238330097003708664015130895868597 : Int) * 1099511627776 ≤ (1653079196727 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 305877282200616179553573545584724265848468344716768076551039377506225262519483096952070354539189019081237996281636659239283104654759732839890209285519552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G013082F01AtanPositive.hi) = N3.frac (1653079196727) 1099511627776 := root129_rup_cert (1653079196727 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082F01AtanValue.lo = N3.frac (1653079196725) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G013082F01AtanValue.hi = N3.frac (1653079196727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653079196725 : Int) * 1099511627776 = (1653079196725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082F01AtanPositive.lo) = q11EdgeS003G013082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653079196727 : Int) * 1099511627776 = (1653079196727 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082F01AtanPositive.hi) = q11EdgeS003G013082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082F01 : EV := ⟨⟨((1948517387301 : Rat) / 1099511627776), ((974258693653 : Rat) / 549755813888)⟩, ⟨((2982365314231 : Rat) / 2199023255552), ((2982365314233 : Rat) / 2199023255552)⟩, ⟨((1653079196725 : Rat) / 1099511627776), ((1653079196727 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G013082F01AtU_exact : edge q11EdgeS003G013082F01U q11EdgeS003G013082Y = q11EdgeS003G013082F01 := by
  refine q11Edge082_exact q11EdgeS003G013082F01U q11EdgeS003G013082Y q11EdgeS003G013082F01LogArgument q11EdgeS003G013082F01AtanArgument q11EdgeS003G013082F01LogValue q11EdgeS003G013082F01AtanValue q11EdgeS003G013082F01
    q11EdgeS003G013082F01LogArgument_exact q11EdgeS003G013082F01AtanArgument_exact q11EdgeS003G013082F01LogValue_exact q11EdgeS003G013082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082F01U = N3.frac (4905531284402468702989) (1266692313233418805000) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (1266692313233418805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266692313233418804999 rfl
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (4905531284402468702989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4905531284402468702989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082F01LogValue.lo = N3.frac (2982365314231) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G013082F01LogValue.hi = N3.frac (2982365314233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2982365314231 : Int) * (2199023255552 : Int) = (2982365314231 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.lo) = N3.frac (2982365314231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2982365314233 : Int) * (2199023255552 : Int) = (2982365314233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.hi) = N3.frac (2982365314233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082F01AtanValue.lo = N3.frac (1653079196725) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G013082F01AtanValue.hi = N3.frac (1653079196727) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2982365314231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (783342058679 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.lo) - (1 : Rat)) = N3.frac (783342058679) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4905531284402468702989 : Int) * (783342058679 : Int) * (2785485854429246352254157455360000 : Int) = (3842708975238068876189270260691531 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.lo) - (1 : Rat))) = N3.frac (3842708975238068876189270260691531) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (1653079196725 : Int) * (4352321647545697425397121024 : Int) = (1708804715867033752794921875 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082F01AtanValue.lo) = N3.frac (1708804715867033752794921875) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3842708975238068876189270260691531 : Int) * 4352321647545697425397121024 + (1708804715867033752794921875 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (4936343993392970477978020260691531 : Int) * 2785485854429246352254157455360000 * 4352321647545697425397121024 := rfl
  have hBridge57 : ((q11EdgeS003G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F01AtanValue.lo)) = N3.frac (4936343993392970477978020260691531) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2982365314233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (783342058681 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.hi) - (1 : Rat)) = N3.frac (783342058681) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4905531284402468702989 : Int) * (783342058681 : Int) * (2785485854429246352254157455360000 : Int) = (3842708975247879938758075198097509 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.hi) - (1 : Rat))) = N3.frac (3842708975247879938758075198097509) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (1653079196727 : Int) * (4352321647545697425397121024 : Int) = (1708804715869101173060390625 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082F01AtanValue.hi) = N3.frac (1708804715869101173060390625) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3842708975247879938758075198097509 : Int) * 4352321647545697425397121024 + (1708804715869101173060390625 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (4936343993404104689516725198097509 : Int) * 2785485854429246352254157455360000 * 4352321647545697425397121024 := rfl
  have hBridge77 : ((q11EdgeS003G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F01AtanValue.hi)) = N3.frac (4936343993404104689516725198097509) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1948517387301 : Int) * 2785485854429246352254157455360000 ≤ (4936343993392970477978020260691531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1416438620770221149715378844205056 rfl
  have hInt80 : (4936343993392970477978020260691531 : Int) * 1099511627776 < ((1948517387301 : Int)+1) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369047233659025202538778611154943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F01AtanValue.lo))) = N3.frac (1948517387301) 1099511627776 := root129_rdn_cert (1948517387301 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1948517387306 : Int)-1) * 2785485854429246352254157455360000 < (4936343993404104689516725198097509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516690255977023094913810756009983 rfl
  have hInt84 : (4936343993404104689516725198097509 : Int) * 1099511627776 ≤ (1948517387306 : Int) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268795598452223257340346699350016 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F01AtanValue.hi))) = N3.frac (1948517387306) 1099511627776 := root129_rup_cert (1948517387306 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082F01.g.lo = N3.frac (1948517387301) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1948517387301 : Int) * 1099511627776 = (1948517387301 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F01AtanValue.lo))) = q11EdgeS003G013082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082F01.g.hi = N3.frac (974258693653) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1948517387306 : Int) * 549755813888 = (974258693653 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082F01AtanValue.hi))) = q11EdgeS003G013082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082F01.l.lo = N3.frac (2982365314231) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2982365314231 : Int) * 2199023255552 = (2982365314231 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.lo) = q11EdgeS003G013082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082F01.l.hi = N3.frac (2982365314233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2982365314233 : Int) * 2199023255552 = (2982365314233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082F01LogValue.hi) = q11EdgeS003G013082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082F01.a.lo = N3.frac (1653079196725) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653079196725 : Int) * 1099511627776 = (1653079196725 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G013082F01AtanValue.lo = q11EdgeS003G013082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082F01.a.hi = N3.frac (1653079196727) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653079196727 : Int) * 1099511627776 = (1653079196727 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G013082F01AtanValue.hi = q11EdgeS003G013082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082F01_exact : edge (q11EdgeS003G013082X + frequencyEdge 1) q11EdgeS003G013082Y = q11EdgeS003G013082F01 := by
  rw [q11EdgeS003G013082F01U_exact]
  exact q11EdgeS003G013082F01AtU_exact

end Li2Lean.P0.Q11Data
end
