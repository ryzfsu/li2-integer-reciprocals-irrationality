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
def q11EdgeS003G013082P04U : Rat := ((2055473579627276391739 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082P04LogArgument : Rat := ((4334391836329983785419037399395099387444121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082P04AtanArgument : Rat := ((2055473579627276391739 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082P04U_exact : q11EdgeS003G013082X - pinnedEdge 4 = q11EdgeS003G013082P04U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (24 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (2055473579627276391739 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 4) = N3.frac (2055473579627276391739) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P04U = N3.frac (2055473579627276391739) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2055473579627276391739 : Int) * 1266692313233418805000 = (2055473579627276391739 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 4) = q11EdgeS003G013082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P04LogArgument_exact : q11EdgeS003G013082P04U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P04LogArgument := by
  have hBridge1 : q11EdgeS003G013082P04U = N3.frac (2055473579627276391739) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2055473579627276391739 : Int) * (2055473579627276391739 : Int) * (1604509416404629581060776268527628025000000 : Int) = (4224971636545769341293412399395099387444121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082P04U * q11EdgeS003G013082P04U) = N3.frac (4224971636545769341293412399395099387444121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04U ^ 2) = (q11EdgeS003G013082P04U * q11EdgeS003G013082P04U) := pow_two q11EdgeS003G013082P04U
  have hBridge8 : (q11EdgeS003G013082P04U ^ 2) = N3.frac (4224971636545769341293412399395099387444121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4224971636545769341293412399395099387444121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (4334391836329983785419037399395099387444121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P04U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (4334391836329983785419037399395099387444121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P04LogArgument = N3.frac (4334391836329983785419037399395099387444121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4334391836329983785419037399395099387444121 : Int) * 1604509416404629581060776268527628025000000 = (4334391836329983785419037399395099387444121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082P04U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P04AtanArgument_exact : q11EdgeS003G013082P04U / q11EdgeS003G013082Y = q11EdgeS003G013082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P04U = N3.frac (2055473579627276391739) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2055473579627276391739 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (2055473579627276391739 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P04U / q11EdgeS003G013082Y) = N3.frac (2055473579627276391739) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P04AtanArgument = N3.frac (2055473579627276391739) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2055473579627276391739 : Int) * 330787242475000000000 = (2055473579627276391739 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P04U / q11EdgeS003G013082Y) = q11EdgeS003G013082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P04LogK : Int := 2
def q11EdgeS003G013082P04LogDown : Rat := ((371275027639 : Rat) / 549755813888)
def q11EdgeS003G013082P04LogUp : Rat := ((742550055279 : Rat) / 1099511627776)
def q11EdgeS003G013082P04LogY : Rat := ((-178480786249 : Rat) / 921030841527)
theorem q11EdgeS003G013082P04LogK_exact : logRed q11EdgeS003G013082P04LogArgument = q11EdgeS003G013082P04LogK := by
  have hBridge1 : q11EdgeS003G013082P04LogArgument = N3.frac (4334391836329983785419037399395099387444121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-452414467477880662708144818710811001237719 : Int) * 4334391836329983785419037399395099387444121 + (1222144011387457806141972784979473635732598 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P04LogArgument.num = (4334391836329983785419037399395099387444121 : Int) ∧ q11EdgeS003G013082P04LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (-452414467477880662708144818710811001237719) (1222144011387457806141972784979473635732598) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4334391836329983785419037399395099387444121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4334391836329983785419037399395099387444121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4334391836329983785419037399395099387444121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3209018832809259162121552537055256050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4334391836329983785419037399395099387444121 : Int) * 1 * (3209018832809259162121552537055256050000000 : Int) = (4334391836329983785419037399395099387444121 : Int) * 1604509416404629581060776268527628025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P04LogArgument / pow2z (1 : Int)) = N3.frac (4334391836329983785419037399395099387444121) (3209018832809259162121552537055256050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3209018832809259162121552537055256050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3209018832809259162121552537055256049999999 rfl
  have hInt41 : (4 : Int) * 3209018832809259162121552537055256050000000 < (4334391836329983785419037399395099387444121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167100177752914707770902049964273962332362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G013082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4334391836329983785419037399395099387444121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G013082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G013082P04LogDown_exact : rdn (q11EdgeS003G013082P04LogArgument / pow2z q11EdgeS003G013082P04LogK) = q11EdgeS003G013082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogArgument = N3.frac (4334391836329983785419037399395099387444121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4334391836329983785419037399395099387444121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (4334391836329983785419037399395099387444121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P04LogArgument / pow2z q11EdgeS003G013082P04LogK) = N3.frac (4334391836329983785419037399395099387444121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6418037665618518324243105074110512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (742550055278 : Int) * 6418037665618518324243105074110512100000000 ≤ (4334391836329983785419037399395099387444121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 869384054598504976804518710098113151504896 rfl
  have hInt18 : (4334391836329983785419037399395099387444121 : Int) * 1099511627776 < ((742550055278 : Int)+1) * 6418037665618518324243105074110512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5548653611020013347438586364012398948495103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P04LogArgument / pow2z q11EdgeS003G013082P04LogK)) = N3.frac (742550055278) 1099511627776 := root129_rdn_cert (742550055278 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P04LogDown = N3.frac (371275027639) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (742550055278 : Int) * 549755813888 = (371275027639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P04LogArgument / pow2z q11EdgeS003G013082P04LogK)) = q11EdgeS003G013082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P04LogUp_exact : rup (q11EdgeS003G013082P04LogArgument / pow2z q11EdgeS003G013082P04LogK) = q11EdgeS003G013082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogArgument = N3.frac (4334391836329983785419037399395099387444121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6418037665618518324243105074110512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4334391836329983785419037399395099387444121 : Int) * 1 * (6418037665618518324243105074110512100000000 : Int) = (4334391836329983785419037399395099387444121 : Int) * 1604509416404629581060776268527628025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P04LogArgument / pow2z q11EdgeS003G013082P04LogK) = N3.frac (4334391836329983785419037399395099387444121) (6418037665618518324243105074110512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6418037665618518324243105074110512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((742550055279 : Int)-1) * 6418037665618518324243105074110512100000000 < (4334391836329983785419037399395099387444121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869384054598504976804518710098113151504895 rfl
  have hInt18 : (4334391836329983785419037399395099387444121 : Int) * 1099511627776 ≤ (742550055279 : Int) * 6418037665618518324243105074110512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5548653611020013347438586364012398948495104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P04LogArgument / pow2z q11EdgeS003G013082P04LogK)) = N3.frac (742550055279) 1099511627776 := root129_rup_cert (742550055279 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P04LogUp = N3.frac (742550055279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (742550055279 : Int) * 1099511627776 = (742550055279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P04LogArgument / pow2z q11EdgeS003G013082P04LogK)) = q11EdgeS003G013082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P04LogY_exact : logCoordinate q11EdgeS003G013082P04LogDown = q11EdgeS003G013082P04LogY := by
  have hBridge1 : q11EdgeS003G013082P04LogDown = N3.frac (371275027639) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((371275027639 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-178480786249 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P04LogDown - (1 : Rat)) = N3.frac (-178480786249) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((371275027639 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (921030841527 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P04LogDown + (1 : Rat)) = N3.frac (921030841527) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-178480786249 : Int) * 549755813888 * (921030841527 : Int) = (-178480786249 : Int) * 549755813888 * (921030841527 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P04LogDown - (1 : Rat)) / (q11EdgeS003G013082P04LogDown + (1 : Rat))) = N3.frac (-178480786249) (921030841527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P04LogDown = ((q11EdgeS003G013082P04LogDown - (1 : Rat)) / (q11EdgeS003G013082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P04LogDown = N3.frac (-178480786249) (921030841527) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt23 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-178480786249 : Int) * 921030841527 = (-178480786249 : Int) * 921030841527 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P04LogDown = q11EdgeS003G013082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P04LogH0 : Rat := ((57096302886169915717191852525838885938096907122598865985441984722161454323072407285609929667738629813892090860633571625796 : Rat) / 56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955)
def q11EdgeS003G013082P04LogH1 : Rat := ((22664833813200489117338516356524720225650624830207204342608210050269394058514810764405387187330841 : Rat) / 66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395)
def q11EdgeS003G013082P04LogH2 : Rat := ((16100948908359835185433545615261031177378676173287951593690609098798201376 : Rat) / 78340170754511214341917919718698722490796512533131210918032849562285397755)
def q11EdgeS003G013082P04LogH3 : Rat := ((2717999955746016419955987714734050381147974374365 : Rat) / 18469968856362859550011607174258751243397665242319)
def q11EdgeS003G013082P04LogH4 : Rat := ((356221275593474915259964 : Rat) / 3110425307161090554869673)
def q11EdgeS003G013082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P04LogP1 : Rat := ((31855391060061227490001 : Rat) / 848297811043933787691729)
def q11EdgeS003G013082P04LogP2 : Rat := ((1014765939589428774875211938387651822554980001 : Rat) / 719609176221929592857595084711379918573935009441)
def q11EdgeS003G013082P04LogP3 : Rat := ((32325765840051721037086146118078248401591002062361545524283982470001 : Rat) / 610442888996191280586373400405444590837375422336087357802853373212613489)
def q11EdgeS003G013082P04LogP4 : Rat := ((1029749912150816209767154381614804571874121557793137547093323799983101577430426445509960001 : Rat) / 517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481)
def q11EdgeS003G013082P04LogP5 : Rat := ((32803086145627945062769439097619581085964563102634779010537433836457996290326425040086645719278618107307137450001 : Rat) / 439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649)
def q11EdgeS003G013082P04LogP6 : Rat := ((1044955137145854749867700105707722163756498516300320505746156720097868082496235495740858731953463342029616668042051297694315868864940001 : Rat) / 372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121)
theorem q11EdgeS003G013082P04LogH6_exact : hsum (q11EdgeS003G013082P04LogY ^ 2) 6 0 = q11EdgeS003G013082P04LogH6 := by
  have hBridge1 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt2 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge6 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge8 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P04LogH5_exact : hsum (q11EdgeS003G013082P04LogY ^ 2) 5 1 = q11EdgeS003G013082P04LogH5 := by
  have hBridge1 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt2 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge6 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge8 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31855391060061227490001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 848297811043933787691729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH6)) = q11EdgeS003G013082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 5 0 q11EdgeS003G013082P04LogH6 q11EdgeS003G013082P04LogH5 q11EdgeS003G013082P04LogH6_exact hBridge32
theorem q11EdgeS003G013082P04LogH4_exact : hsum (q11EdgeS003G013082P04LogY ^ 2) 4 2 = q11EdgeS003G013082P04LogH4 := by
  have hBridge1 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt2 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge6 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge8 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogH4 = N3.frac (356221275593474915259964) (3110425307161090554869673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9331275921483271664609019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31855391060061227490001 : Int) * (1 : Int) * (9331275921483271664609019 : Int) = (31855391060061227490001 : Int) * 848297811043933787691729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH5) = N3.frac (31855391060061227490001) (9331275921483271664609019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9331275921483271664609019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3110425307161090554869673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9331275921483271664609019 + (31855391060061227490001 : Int) * 9) * (3110425307161090554869673 : Int) = (356221275593474915259964 : Int) * 9 * 9331275921483271664609019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH5)) = N3.frac (356221275593474915259964) (3110425307161090554869673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3110425307161090554869673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3110425307161090554869673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356221275593474915259964 : Int) * 3110425307161090554869673 = (356221275593474915259964 : Int) * 3110425307161090554869673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH5)) = q11EdgeS003G013082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 4 1 q11EdgeS003G013082P04LogH5 q11EdgeS003G013082P04LogH4 q11EdgeS003G013082P04LogH5_exact hBridge32
theorem q11EdgeS003G013082P04LogH3_exact : hsum (q11EdgeS003G013082P04LogY ^ 2) 3 3 = q11EdgeS003G013082P04LogH3 := by
  have hBridge1 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt2 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge6 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge8 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogH3 = N3.frac (2717999955746016419955987714734050381147974374365) (18469968856362859550011607174258751243397665242319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P04LogH4 = N3.frac (356221275593474915259964) (3110425307161090554869673) := rfl
  have hInt19 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3110425307161090554869673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2638566979480408507144515310608393034771095034617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31855391060061227490001 : Int) * (356221275593474915259964 : Int) * (2638566979480408507144515310608393034771095034617 : Int) = (11347568037943987544496057732236763768125619964 : Int) * 848297811043933787691729 * 3110425307161090554869673 := rfl
  have hBridge23 : ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH4) = N3.frac (11347568037943987544496057732236763768125619964) (2638566979480408507144515310608393034771095034617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2638566979480408507144515310608393034771095034617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18469968856362859550011607174258751243397665242319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2638566979480408507144515310608393034771095034617 + (11347568037943987544496057732236763768125619964 : Int) * 7) * (18469968856362859550011607174258751243397665242319 : Int) = (2717999955746016419955987714734050381147974374365 : Int) * 7 * 2638566979480408507144515310608393034771095034617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH4)) = N3.frac (2717999955746016419955987714734050381147974374365) (18469968856362859550011607174258751243397665242319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18469968856362859550011607174258751243397665242319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18469968856362859550011607174258751243397665242319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2717999955746016419955987714734050381147974374365 : Int) * 18469968856362859550011607174258751243397665242319 = (2717999955746016419955987714734050381147974374365 : Int) * 18469968856362859550011607174258751243397665242319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH4)) = q11EdgeS003G013082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 3 2 q11EdgeS003G013082P04LogH4 q11EdgeS003G013082P04LogH3 q11EdgeS003G013082P04LogH4_exact hBridge32
theorem q11EdgeS003G013082P04LogH2_exact : hsum (q11EdgeS003G013082P04LogY ^ 2) 2 4 = q11EdgeS003G013082P04LogH2 := by
  have hBridge1 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt2 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge6 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge8 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogH2 = N3.frac (16100948908359835185433545615261031177378676173287951593690609098798201376) (78340170754511214341917919718698722490796512533131210918032849562285397755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P04LogH3 = N3.frac (2717999955746016419955987714734050381147974374365) (18469968856362859550011607174258751243397665242319) := rfl
  have hInt19 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18469968856362859550011607174258751243397665242319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15668034150902242868383583943739744498159302506626242183606569912457079551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31855391060061227490001 : Int) * (2717999955746016419955987714734050381147974374365 : Int) * (15668034150902242868383583943739744498159302506626242183606569912457079551 : Int) = (86582951491518463409992334304257335843874733332341882016807837268224365 : Int) * 848297811043933787691729 * 18469968856362859550011607174258751243397665242319 := rfl
  have hBridge23 : ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH3) = N3.frac (86582951491518463409992334304257335843874733332341882016807837268224365) (15668034150902242868383583943739744498159302506626242183606569912457079551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15668034150902242868383583943739744498159302506626242183606569912457079551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78340170754511214341917919718698722490796512533131210918032849562285397755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15668034150902242868383583943739744498159302506626242183606569912457079551 + (86582951491518463409992334304257335843874733332341882016807837268224365 : Int) * 5) * (78340170754511214341917919718698722490796512533131210918032849562285397755 : Int) = (16100948908359835185433545615261031177378676173287951593690609098798201376 : Int) * 5 * 15668034150902242868383583943739744498159302506626242183606569912457079551 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH3)) = N3.frac (16100948908359835185433545615261031177378676173287951593690609098798201376) (78340170754511214341917919718698722490796512533131210918032849562285397755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78340170754511214341917919718698722490796512533131210918032849562285397755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78340170754511214341917919718698722490796512533131210918032849562285397755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16100948908359835185433545615261031177378676173287951593690609098798201376 : Int) * 78340170754511214341917919718698722490796512533131210918032849562285397755 = (16100948908359835185433545615261031177378676173287951593690609098798201376 : Int) * 78340170754511214341917919718698722490796512533131210918032849562285397755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH3)) = q11EdgeS003G013082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 2 3 q11EdgeS003G013082P04LogH3 q11EdgeS003G013082P04LogH2 q11EdgeS003G013082P04LogH3_exact hBridge32
theorem q11EdgeS003G013082P04LogH1_exact : hsum (q11EdgeS003G013082P04LogY ^ 2) 1 5 = q11EdgeS003G013082P04LogH1 := by
  have hBridge1 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt2 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge6 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge8 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogH1 = N3.frac (22664833813200489117338516356524720225650624830207204342608210050269394058514810764405387187330841) (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P04LogH2 = N3.frac (16100948908359835185433545615261031177378676173287951593690609098798201376) (78340170754511214341917919718698722490796512533131210918032849562285397755) := rfl
  have hInt19 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78340170754511214341917919718698722490796512533131210918032849562285397755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31855391060061227490001 : Int) * (16100948908359835185433545615261031177378676173287951593690609098798201376 : Int) * (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 : Int) = (512902023913868473717426424890614592529258327384609926156155186491307344640394365055865824441376 : Int) * 848297811043933787691729 * 78340170754511214341917919718698722490796512533131210918032849562285397755 := rfl
  have hBridge23 : ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH2) = N3.frac (512902023913868473717426424890614592529258327384609926156155186491307344640394365055865824441376) (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 + (512902023913868473717426424890614592529258327384609926156155186491307344640394365055865824441376 : Int) * 3) * (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 : Int) = (22664833813200489117338516356524720225650624830207204342608210050269394058514810764405387187330841 : Int) * 3 * 66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH2)) = N3.frac (22664833813200489117338516356524720225650624830207204342608210050269394058514810764405387187330841) (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22664833813200489117338516356524720225650624830207204342608210050269394058514810764405387187330841 : Int) * 66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 = (22664833813200489117338516356524720225650624830207204342608210050269394058514810764405387187330841 : Int) * 66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH2)) = q11EdgeS003G013082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 1 4 q11EdgeS003G013082P04LogH2 q11EdgeS003G013082P04LogH1 q11EdgeS003G013082P04LogH2_exact hBridge32
theorem q11EdgeS003G013082P04LogH0_exact : hsum (q11EdgeS003G013082P04LogY ^ 2) 0 6 = q11EdgeS003G013082P04LogH0 := by
  have hBridge1 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt2 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge6 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge8 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P04LogH0 = N3.frac (57096302886169915717191852525838885938096907122598865985441984722161454323072407285609929667738629813892090860633571625796) (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P04LogH1 = N3.frac (22664833813200489117338516356524720225650624830207204342608210050269394058514810764405387187330841) (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395) := rfl
  have hInt19 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31855391060061227490001 : Int) * (22664833813200489117338516356524720225650624830207204342608210050269394058514810764405387187330841 : Int) * (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 : Int) = (721997144430800281901764724586541498671143389158321941258625665444599014042343196734105181608125455664404292581206420841 : Int) * 848297811043933787691729 * 66455795367859861930863269794902316899364099508467783249356164591334260141623249198048564088668395 := rfl
  have hBridge23 : ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH1) = N3.frac (721997144430800281901764724586541498671143389158321941258625665444599014042343196734105181608125455664404292581206420841) (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 + (721997144430800281901764724586541498671143389158321941258625665444599014042343196734105181608125455664404292581206420841 : Int) * 1) * (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 : Int) = (57096302886169915717191852525838885938096907122598865985441984722161454323072407285609929667738629813892090860633571625796 : Int) * 1 * 56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH1)) = N3.frac (57096302886169915717191852525838885938096907122598865985441984722161454323072407285609929667738629813892090860633571625796) (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57096302886169915717191852525838885938096907122598865985441984722161454323072407285609929667738629813892090860633571625796 : Int) * 56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 = (57096302886169915717191852525838885938096907122598865985441984722161454323072407285609929667738629813892090860633571625796 : Int) * 56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P04LogY ^ 2) * q11EdgeS003G013082P04LogH1)) = q11EdgeS003G013082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 0 5 q11EdgeS003G013082P04LogH1 q11EdgeS003G013082P04LogH0 q11EdgeS003G013082P04LogH1_exact hBridge32
theorem q11EdgeS003G013082P04LogP0_exact : (q11EdgeS003G013082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P04LogP0 := by
  have hBridge1 : q11EdgeS003G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P04LogP1_exact : (q11EdgeS003G013082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P04LogP1 := by
  have hBridge1 : q11EdgeS003G013082P04LogP1 = N3.frac (31855391060061227490001) (848297811043933787691729) := rfl
  have hBridge2 : q11EdgeS003G013082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt4 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge8 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge10 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31855391060061227490001 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 1 * 848297811043933787691729 := rfl
  have hBridge15 : (q11EdgeS003G013082P04LogP0 * (q11EdgeS003G013082P04LogY ^ 2)) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31855391060061227490001 : Int) * 848297811043933787691729 = (31855391060061227490001 : Int) * 848297811043933787691729 := rfl
  have hBridge19 : (q11EdgeS003G013082P04LogP0 * (q11EdgeS003G013082P04LogY ^ 2)) = q11EdgeS003G013082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 0 q11EdgeS003G013082P04LogP0 q11EdgeS003G013082P04LogP1 q11EdgeS003G013082P04LogP0_exact hBridge19
theorem q11EdgeS003G013082P04LogP2_exact : (q11EdgeS003G013082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P04LogP2 := by
  have hBridge1 : q11EdgeS003G013082P04LogP2 = N3.frac (1014765939589428774875211938387651822554980001) (719609176221929592857595084711379918573935009441) := rfl
  have hBridge2 : q11EdgeS003G013082P04LogP1 = N3.frac (31855391060061227490001) (848297811043933787691729) := rfl
  have hBridge3 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt4 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge8 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge10 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge9.trans hBridge8
  have hInt11 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (719609176221929592857595084711379918573935009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31855391060061227490001 : Int) * (31855391060061227490001 : Int) * (719609176221929592857595084711379918573935009441 : Int) = (1014765939589428774875211938387651822554980001 : Int) * 848297811043933787691729 * 848297811043933787691729 := rfl
  have hBridge15 : (q11EdgeS003G013082P04LogP1 * (q11EdgeS003G013082P04LogY ^ 2)) = N3.frac (1014765939589428774875211938387651822554980001) (719609176221929592857595084711379918573935009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (719609176221929592857595084711379918573935009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (719609176221929592857595084711379918573935009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1014765939589428774875211938387651822554980001 : Int) * 719609176221929592857595084711379918573935009441 = (1014765939589428774875211938387651822554980001 : Int) * 719609176221929592857595084711379918573935009441 := rfl
  have hBridge19 : (q11EdgeS003G013082P04LogP1 * (q11EdgeS003G013082P04LogY ^ 2)) = q11EdgeS003G013082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 1 q11EdgeS003G013082P04LogP1 q11EdgeS003G013082P04LogP2 q11EdgeS003G013082P04LogP1_exact hBridge19
theorem q11EdgeS003G013082P04LogP3_exact : (q11EdgeS003G013082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P04LogP3 := by
  have hBridge1 : q11EdgeS003G013082P04LogP3 = N3.frac (32325765840051721037086146118078248401591002062361545524283982470001) (610442888996191280586373400405444590837375422336087357802853373212613489) := rfl
  have hBridge2 : q11EdgeS003G013082P04LogP2 = N3.frac (1014765939589428774875211938387651822554980001) (719609176221929592857595084711379918573935009441) := rfl
  have hBridge3 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt4 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge8 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge10 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge9.trans hBridge8
  have hInt11 : (719609176221929592857595084711379918573935009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (610442888996191280586373400405444590837375422336087357802853373212613489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1014765939589428774875211938387651822554980001 : Int) * (31855391060061227490001 : Int) * (610442888996191280586373400405444590837375422336087357802853373212613489 : Int) = (32325765840051721037086146118078248401591002062361545524283982470001 : Int) * 719609176221929592857595084711379918573935009441 * 848297811043933787691729 := rfl
  have hBridge15 : (q11EdgeS003G013082P04LogP2 * (q11EdgeS003G013082P04LogY ^ 2)) = N3.frac (32325765840051721037086146118078248401591002062361545524283982470001) (610442888996191280586373400405444590837375422336087357802853373212613489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610442888996191280586373400405444590837375422336087357802853373212613489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (610442888996191280586373400405444590837375422336087357802853373212613489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32325765840051721037086146118078248401591002062361545524283982470001 : Int) * 610442888996191280586373400405444590837375422336087357802853373212613489 = (32325765840051721037086146118078248401591002062361545524283982470001 : Int) * 610442888996191280586373400405444590837375422336087357802853373212613489 := rfl
  have hBridge19 : (q11EdgeS003G013082P04LogP2 * (q11EdgeS003G013082P04LogY ^ 2)) = q11EdgeS003G013082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 2 q11EdgeS003G013082P04LogP2 q11EdgeS003G013082P04LogP3 q11EdgeS003G013082P04LogP2_exact hBridge19
theorem q11EdgeS003G013082P04LogP4_exact : (q11EdgeS003G013082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P04LogP4 := by
  have hBridge1 : q11EdgeS003G013082P04LogP4 = N3.frac (1029749912150816209767154381614804571874121557793137547093323799983101577430426445509960001) (517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481) := rfl
  have hBridge2 : q11EdgeS003G013082P04LogP3 = N3.frac (32325765840051721037086146118078248401591002062361545524283982470001) (610442888996191280586373400405444590837375422336087357802853373212613489) := rfl
  have hBridge3 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt4 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge8 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge10 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge9.trans hBridge8
  have hInt11 : (610442888996191280586373400405444590837375422336087357802853373212613489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32325765840051721037086146118078248401591002062361545524283982470001 : Int) * (31855391060061227490001 : Int) * (517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481 : Int) = (1029749912150816209767154381614804571874121557793137547093323799983101577430426445509960001 : Int) * 610442888996191280586373400405444590837375422336087357802853373212613489 * 848297811043933787691729 := rfl
  have hBridge15 : (q11EdgeS003G013082P04LogP3 * (q11EdgeS003G013082P04LogY ^ 2)) = N3.frac (1029749912150816209767154381614804571874121557793137547093323799983101577430426445509960001) (517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029749912150816209767154381614804571874121557793137547093323799983101577430426445509960001 : Int) * 517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481 = (1029749912150816209767154381614804571874121557793137547093323799983101577430426445509960001 : Int) * 517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481 := rfl
  have hBridge19 : (q11EdgeS003G013082P04LogP3 * (q11EdgeS003G013082P04LogY ^ 2)) = q11EdgeS003G013082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 3 q11EdgeS003G013082P04LogP3 q11EdgeS003G013082P04LogP4 q11EdgeS003G013082P04LogP3_exact hBridge19
theorem q11EdgeS003G013082P04LogP5_exact : (q11EdgeS003G013082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P04LogP5 := by
  have hBridge1 : q11EdgeS003G013082P04LogP5 = N3.frac (32803086145627945062769439097619581085964563102634779010537433836457996290326425040086645719278618107307137450001) (439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649) := rfl
  have hBridge2 : q11EdgeS003G013082P04LogP4 = N3.frac (1029749912150816209767154381614804571874121557793137547093323799983101577430426445509960001) (517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481) := rfl
  have hBridge3 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt4 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge8 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge10 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge9.trans hBridge8
  have hInt11 : (517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1029749912150816209767154381614804571874121557793137547093323799983101577430426445509960001 : Int) * (31855391060061227490001 : Int) * (439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649 : Int) = (32803086145627945062769439097619581085964563102634779010537433836457996290326425040086645719278618107307137450001 : Int) * 517837366502804118941791712687550521293746229936112596748229853958448780324337006738040759132481 * 848297811043933787691729 := rfl
  have hBridge15 : (q11EdgeS003G013082P04LogP4 * (q11EdgeS003G013082P04LogY ^ 2)) = N3.frac (32803086145627945062769439097619581085964563102634779010537433836457996290326425040086645719278618107307137450001) (439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32803086145627945062769439097619581085964563102634779010537433836457996290326425040086645719278618107307137450001 : Int) * 439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649 = (32803086145627945062769439097619581085964563102634779010537433836457996290326425040086645719278618107307137450001 : Int) * 439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649 := rfl
  have hBridge19 : (q11EdgeS003G013082P04LogP4 * (q11EdgeS003G013082P04LogY ^ 2)) = q11EdgeS003G013082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 4 q11EdgeS003G013082P04LogP4 q11EdgeS003G013082P04LogP5 q11EdgeS003G013082P04LogP4_exact hBridge19
theorem q11EdgeS003G013082P04LogP6_exact : (q11EdgeS003G013082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P04LogP6 := by
  have hBridge1 : q11EdgeS003G013082P04LogP6 = N3.frac (1044955137145854749867700105707722163756498516300320505746156720097868082496235495740858731953463342029616668042051297694315868864940001) (372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121) := rfl
  have hBridge2 : q11EdgeS003G013082P04LogP5 = N3.frac (32803086145627945062769439097619581085964563102634779010537433836457996290326425040086645719278618107307137450001) (439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649) := rfl
  have hBridge3 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hInt4 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge8 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge10 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge9.trans hBridge8
  have hInt11 : (439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32803086145627945062769439097619581085964563102634779010537433836457996290326425040086645719278618107307137450001 : Int) * (31855391060061227490001 : Int) * (372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121 : Int) = (1044955137145854749867700105707722163756498516300320505746156720097868082496235495740858731953463342029616668042051297694315868864940001 : Int) * 439280304481084016378883801048719567060460496624212031513117083558832638771662837056175255736081852142033921309498949649 * 848297811043933787691729 := rfl
  have hBridge15 : (q11EdgeS003G013082P04LogP5 * (q11EdgeS003G013082P04LogY ^ 2)) = N3.frac (1044955137145854749867700105707722163756498516300320505746156720097868082496235495740858731953463342029616668042051297694315868864940001) (372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1044955137145854749867700105707722163756498516300320505746156720097868082496235495740858731953463342029616668042051297694315868864940001 : Int) * 372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121 = (1044955137145854749867700105707722163756498516300320505746156720097868082496235495740858731953463342029616668042051297694315868864940001 : Int) * 372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121 := rfl
  have hBridge19 : (q11EdgeS003G013082P04LogP5 * (q11EdgeS003G013082P04LogY ^ 2)) = q11EdgeS003G013082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04LogY ^ 2) 5 q11EdgeS003G013082P04LogP5 q11EdgeS003G013082P04LogP6 q11EdgeS003G013082P04LogP5_exact hBridge19
def q11EdgeS003G013082P04LogPositive : QI := ⟨((34145445529 : Rat) / 34359738368), ((546327129707 : Rat) / 549755813888)⟩
theorem q11EdgeS003G013082P04LogPositive_exact : logPos q11EdgeS003G013082P04LogArgument q11EdgeS003G013082P04LogK = q11EdgeS003G013082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P04LogArgument q11EdgeS003G013082P04LogK q11EdgeS003G013082P04LogDown q11EdgeS003G013082P04LogUp q11EdgeS003G013082P04LogY q11EdgeS003G013082P04LogH0 q11EdgeS003G013082P04LogP6 q11EdgeS003G013082P04LogPositive
    q11EdgeS003G013082P04LogDown_exact q11EdgeS003G013082P04LogUp_exact q11EdgeS003G013082P04LogY_exact q11EdgeS003G013082P04LogH0_exact q11EdgeS003G013082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P04LogDown = N3.frac (371275027639) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082P04LogUp = N3.frac (742550055279) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P04LogY = N3.frac (-178480786249) (921030841527) := rfl
  have hBridge7 : q11EdgeS003G013082P04LogH0 = N3.frac (57096302886169915717191852525838885938096907122598865985441984722161454323072407285609929667738629813892090860633571625796) (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955) := rfl
  have hBridge8 : q11EdgeS003G013082P04LogP6 = N3.frac (1044955137145854749867700105707722163756498516300320505746156720097868082496235495740858731953463342029616668042051297694315868864940001) (372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (371275027639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371275027638 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (921030841527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921030841526 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-178480786249 : Int) * 1 < (0 : Int) * 921030841527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178480786248 rfl
  have hBridge16 : q11EdgeS003G013082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082P04LogY) = N3.frac (178480786249) (921030841527) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-178480786249) (921030841527))
  have hInt18 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-178480786249 : Int) * (57096302886169915717191852525838885938096907122598865985441984722161454323072407285609929667738629813892090860633571625796 : Int) * (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 : Int) = (-10190593031034654505414464565188580950529765925996573837317467620986422182303263313692816150619581979013412919648426946057127290479204 : Int) * 921030841527 * 56374305741739115435290087801252344439425763733440544044183359056716855309030064088875824486130504358227686568052365204955 := rfl
  have hBridge22 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0) = N3.frac (-10190593031034654505414464565188580950529765925996573837317467620986422182303263313692816150619581979013412919648426946057127290479204) (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10190593031034654505414464565188580950529765925996573837317467620986422182303263313692816150619581979013412919648426946057127290479204 : Int) * (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 : Int) = (-20381186062069309010828929130377161901059531851993147674634935241972844364606526627385632301239163958026825839296853892114254580958408 : Int) * 1 * 51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) = N3.frac (-20381186062069309010828929130377161901059531851993147674634935241972844364606526627385632301239163958026825839296853892114254580958408) (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343213412391342286665934857881325130844930128512493243797728155527222714249866865587106481560631557689271120316965129288227441725516915289327788406409655767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178480786249 : Int) * (1044955137145854749867700105707722163756498516300320505746156720097868082496235495740858731953463342029616668042051297694315868864940001 : Int) * (343213412391342286665934857881325130844930128512493243797728155527222714249866865587106481560631557689271120316965129288227441725516915289327788406409655767 : Int) = (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249 : Int) * 921030841527 * 372640520726016309635525291496078470869030078835888180916207869074365955187027235718313072577208702223123638316231988039989188623101289704753121 := rfl
  have hBridge32 : ((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) = N3.frac (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249) (343213412391342286665934857881325130844930128512493243797728155527222714249866865587106481560631557689271120316965129288227441725516915289327788406409655767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (921030841527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-178480786249 : Int) * (-178480786249 : Int) * (848297811043933787691729 : Int) = (31855391060061227490001 : Int) * 921030841527 * 921030841527 := rfl
  have hBridge37 : (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) = N3.frac (31855391060061227490001) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082P04LogY ^ 2) = (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogY) := pow_two q11EdgeS003G013082P04LogY
  have hBridge39 : (q11EdgeS003G013082P04LogY ^ 2) = N3.frac (31855391060061227490001) (848297811043933787691729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 848297811043933787691729 - (31855391060061227490001 : Int) * 1) * (848297811043933787691729 : Int) = (816442419983872560201728 : Int) * 1 * 848297811043933787691729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2)) = N3.frac (816442419983872560201728) (848297811043933787691729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (343213412391342286665934857881325130844930128512493243797728155527222714249866865587106481560631557689271120316965129288227441725516915289327788406409655767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (848297811043933787691729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (330325017152729515595453958022029963154806409206517807520018027871924175070967159074407688966752783070384727041176553216657529153428175214575974934846111744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (816442419983872560201728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249 : Int) * 848297811043933787691729 * (330325017152729515595453958022029963154806409206517807520018027871924175070967159074407688966752783070384727041176553216657529153428175214575974934846111744 : Int) = (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249 : Int) * 343213412391342286665934857881325130844930128512493243797728155527222714249866865587106481560631557689271120316965129288227441725516915289327788406409655767 * (816442419983872560201728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))) = N3.frac (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249) (330325017152729515595453958022029963154806409206517807520018027871924175070967159074407688966752783070384727041176553216657529153428175214575974934846111744) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (330325017152729515595453958022029963154806409206517807520018027871924175070967159074407688966752783070384727041176553216657529153428175214575974934846111744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249 : Int) * (165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872 : Int) = (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249 : Int) * 1 * 330325017152729515595453958022029963154806409206517807520018027871924175070967159074407688966752783070384727041176553216657529153428175214575974934846111744 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2)))) = N3.frac (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249) (165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G013082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G013082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G013082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((742550055279 : Int) * 549755813888 - (371275027639 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G013082P04LogUp - q11EdgeS003G013082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (742550055278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (371275027639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (742550055278 : Int) = (1 : Int) * 1099511627776 * (371275027639 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082P04LogUp - q11EdgeS003G013082P04LogDown) / q11EdgeS003G013082P04LogDown) = N3.frac (1) (742550055278) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20381186062069309010828929130377161901059531851993147674634935241972844364606526627385632301239163958026825839296853892114254580958408 : Int) * 165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872 - (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249 : Int) * 51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285) * (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) = (-24960097377790360329942016821145972642313445449057005666159233419471459740140371455400388720227421458429870236610180894458024792024226758646225889834062399401 : Int) * 51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 * 165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) = N3.frac (-24960097377790360329942016821145972642313445449057005666159233419471459740140371455400388720227421458429870236610180894458024792024226758646225889834062399401) (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24960097377790360329942016821145972642313445449057005666159233419471459740140371455400388720227421458429870236610180894458024792024226758646225889834062399401 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720) * (6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 : Int) = (6026362088272495642245445432546062650307339363980198364416407639563277847041620201577171370065915355426730294952869797412229379403756127143674649262090433743014324633862823 : Int) * 63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) + ((q11EdgeS003G013082P04LogK : Rat) * L2.lo)) = N3.frac (6026362088272495642245445432546062650307339363980198364416407639563277847041620201577171370065915355426730294952869797412229379403756127143674649262090433743014324633862823) (6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20381186062069309010828929130377161901059531851993147674634935241972844364606526627385632301239163958026825839296853892114254580958408 : Int) * 165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872 + (186504414472723781547538343596054664378103386572483146476271373813042515592610105862490757233491276964045190356220947007272257133172070568690846249 : Int) * 51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285) * (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) = (-24960097234181961185944705029541448073351353877917398005347210632742501904097634449090607206109538388641586974295384320167895596424588766103731551942110787671 : Int) * 51922474257814365417857824480949163923525970248055421592034907061497522167041057569920043145866730769003387226043664478122437480166285 * 165162508576364757797726979011014981577403204603258903760009013935962087535483579537203844483376391535192363520588276608328764576714087607287987467423055872 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) = N3.frac (-24960097234181961185944705029541448073351353877917398005347210632742501904097634449090607206109538388641586974295384320167895596424588766103731551942110787671) (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (742550055278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24960097234181961185944705029541448073351353877917398005347210632742501904097634449090607206109538388641586974295384320167895596424588766103731551942110787671 : Int) * 742550055278 + (1 : Int) * 63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720) * (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) = (-24960097234096327139660654633928510064830374101626804563853936888102521547008534422789496271830347418281366852864098632366648224238400179942661916338853689431 : Int) * 63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 * 742550055278 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) + ((q11EdgeS003G013082P04LogUp - q11EdgeS003G013082P04LogDown) / q11EdgeS003G013082P04LogDown)) = N3.frac (-24960097234096327139660654633928510064830374101626804563853936888102521547008534422789496271830347418281366852864098632366648224238400179942661916338853689431) (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24960097234096327139660654633928510064830374101626804563853936888102521547008534422789496271830347418281366852864098632366648224238400179942661916338853689431 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720) * (6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 : Int) = (6026362101976226529697431489715143712718392174770134681680954701379822146074503270934240696066071414347795658264473542259858419902172985024455548521588892359996951582211417 : Int) * 63587565801900431752124886919240767907300233772254677947603470365345403701161178121823480126099910741049059955426486494206574362034923728805875174957876510720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) + ((q11EdgeS003G013082P04LogUp - q11EdgeS003G013082P04LogDown) / q11EdgeS003G013082P04LogDown)) + ((q11EdgeS003G013082P04LogK : Rat) * L2.hi)) = N3.frac (6026362101976226529697431489715143712718392174770134681680954701379822146074503270934240696066071414347795658264473542259858419902172985024455548521588892359996951582211417) (6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1092654256928 : Int) * 6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 ≤ (6026362088272495642245445432546062650307339363980198364416407639563277847041620201577171370065915355426730294952869797412229379403756127143674649262090433743014324633862823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3055550197824849634989423958424768354077850873365093578884223096976309183049030068478790596723045628698239176472353485436093880532108981228080974019940547063807727420571648 rfl
  have hInt115 : (6026362088272495642245445432546062650307339363980198364416407639563277847041620201577171370065915355426730294952869797412229379403756127143674649262090433743014324633862823 : Int) * 1099511627776 < ((1092654256928 : Int)+1) * 6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3008632636981633800844019389433733834347235507808486395061725538634786598388002451989299472675825863787671234926199074817676410036712327747699052888731452936192272579428351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) + ((q11EdgeS003G013082P04LogK : Rat) * L2.lo))) = N3.frac (1092654256928) 1099511627776 := root129_rdn_cert (1092654256928 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1092654259414 : Int)-1) * 6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 < (6026362101976226529697431489715143712718392174770134681680954701379822146074503270934240696066071414347795658264473542259858419902172985024455548521588892359996951582211417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972660370295754350915217919718953323281210251939769876468581320261458451085617108585755714856930712045130257583220667440267576507816467234937369291562420555133791441518591 rfl
  have hInt119 : (6026362101976226529697431489715143712718392174770134681680954701379822146074503270934240696066071414347795658264473542259858419902172985024455548521588892359996951582211417 : Int) * 1099511627776 ≤ (1092654259414 : Int) * 6064182834806483435833443347858502188425086381173579973945948635611095781437032520468090069398871492485910411398552560253770290568821308975780026908672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5091522464510729084918225428139548865143876129233810097477367315349637330351415411882334354541940780440780153815331892813502714061004841740842657617109579444866208558481408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) + ((q11EdgeS003G013082P04LogUp - q11EdgeS003G013082P04LogDown) / q11EdgeS003G013082P04LogDown)) + ((q11EdgeS003G013082P04LogK : Rat) * L2.hi))) = N3.frac (1092654259414) 1099511627776 := root129_rup_cert (1092654259414 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082P04LogPositive.lo = N3.frac (34145445529) (34359738368) := rfl
  have hBridge122 : q11EdgeS003G013082P04LogPositive.hi = N3.frac (546327129707) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1092654256928 : Int) * 34359738368 = (34145445529 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) + ((q11EdgeS003G013082P04LogK : Rat) * L2.lo))) = q11EdgeS003G013082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1092654259414 : Int) * 549755813888 = (546327129707 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082P04LogY * q11EdgeS003G013082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P04LogY) * q11EdgeS003G013082P04LogP6) / ((1 : Rat) - (q11EdgeS003G013082P04LogY ^ 2))))) + ((q11EdgeS003G013082P04LogUp - q11EdgeS003G013082P04LogDown) / q11EdgeS003G013082P04LogDown)) + ((q11EdgeS003G013082P04LogK : Rat) * L2.hi))) = q11EdgeS003G013082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082P04LogValue : QI := ⟨((34145445529 : Rat) / 34359738368), ((546327129707 : Rat) / 549755813888)⟩
theorem q11EdgeS003G013082P04LogValue_exact : logI q11EdgeS003G013082P04LogArgument = q11EdgeS003G013082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P04LogArgument q11EdgeS003G013082P04LogK q11EdgeS003G013082P04LogPositive q11EdgeS003G013082P04LogValue q11EdgeS003G013082P04LogK_exact q11EdgeS003G013082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P04LogArgument = N3.frac (4334391836329983785419037399395099387444121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (4334391836329983785419037399395099387444121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4334391836329983785419037399395099387444120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P04LogPositive.lo = N3.frac (34145445529) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G013082P04LogPositive.hi = N3.frac (546327129707) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G013082P04LogValue.lo = N3.frac (34145445529) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G013082P04LogValue.hi = N3.frac (546327129707) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34145445529 : Int) * 34359738368 = (34145445529 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G013082P04LogPositive.lo = q11EdgeS003G013082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (546327129707 : Int) * 549755813888 = (546327129707 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G013082P04LogPositive.hi = q11EdgeS003G013082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P04AtanMagnitude : Rat := ((2055473579627276391739 : Rat) / 330787242475000000000)
def q11EdgeS003G013082P04AtanReduced : Rat := ((330787242475000000000 : Rat) / 2055473579627276391739)
def q11EdgeS003G013082P04AtanRatio : Rat := ((-732324609727276391739 : Rat) / 8552681560984105566956)
def q11EdgeS003G013082P04AtanDown : Rat := ((-94145843963 : Rat) / 1099511627776)
def q11EdgeS003G013082P04AtanUp : Rat := ((-47072921981 : Rat) / 549755813888)
def q11EdgeS003G013082P04AtanIndex : Nat := 1
theorem q11EdgeS003G013082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P04AtanArgument = q11EdgeS003G013082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P04AtanArgument = N3.frac (2055473579627276391739) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (2055473579627276391739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2055473579627276391739 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P04AtanMagnitude = N3.frac (2055473579627276391739) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2055473579627276391739 : Int) * 330787242475000000000 = (2055473579627276391739 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082P04AtanArgument = q11EdgeS003G013082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P04AtanMagnitude = q11EdgeS003G013082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P04AtanMagnitude = N3.frac (2055473579627276391739) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (2055473579627276391739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1724686337152276391738 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (2055473579627276391739 : Int) = (330787242475000000000 : Int) * 1 * (2055473579627276391739 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P04AtanMagnitude) = N3.frac (330787242475000000000) (2055473579627276391739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P04AtanReduced = N3.frac (330787242475000000000) (2055473579627276391739) := rfl
  have hInt14 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 2055473579627276391739 = (330787242475000000000 : Int) * 2055473579627276391739 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P04AtanMagnitude) = q11EdgeS003G013082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P04AtanIndex_exact : atIdx q11EdgeS003G013082P04AtanReduced = q11EdgeS003G013082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P04AtanReduced = N3.frac (330787242475000000000) (2055473579627276391739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2055473579627276391739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2055473579627276391738 rfl
  have hInt12 : (1 : Int) * 2055473579627276391739 ≤ (330787242475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590824360172723608261 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2055473579627276391739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2055473579627276391738 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (330787242475000000000 : Int) * 8 < (3 : Int) * 2055473579627276391739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3520122799081829175216 rfl
  have hBridge25 : q11EdgeS003G013082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G013082P04AtanIndex]
theorem q11EdgeS003G013082P04AtanRatio_exact : (q11EdgeS003G013082P04AtanReduced - (q11EdgeS003G013082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P04AtanReduced * ((q11EdgeS003G013082P04AtanIndex : Rat) / 4)) = q11EdgeS003G013082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P04AtanReduced = N3.frac (330787242475000000000) (2055473579627276391739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G013082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G013082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8221894318509105566956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 4 - (1 : Int) * 2055473579627276391739) * (8221894318509105566956 : Int) = (-732324609727276391739 : Int) * 2055473579627276391739 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082P04AtanReduced - ((q11EdgeS003G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-732324609727276391739) (8221894318509105566956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (1 : Int) * (2055473579627276391739 : Int) = (82696810618750000000 : Int) * 2055473579627276391739 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082P04AtanReduced * ((q11EdgeS003G013082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (82696810618750000000) (2055473579627276391739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2055473579627276391739 + (82696810618750000000 : Int) * 1) * (2055473579627276391739 : Int) = (2138170390246026391739 : Int) * 1 * 2055473579627276391739 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P04AtanReduced * ((q11EdgeS003G013082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2138170390246026391739) (2055473579627276391739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8221894318509105566956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2055473579627276391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8552681560984105566956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2138170390246026391739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-732324609727276391739 : Int) * 2055473579627276391739 * (8552681560984105566956 : Int) = (-732324609727276391739 : Int) * 8221894318509105566956 * (2138170390246026391739 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P04AtanReduced - ((q11EdgeS003G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P04AtanReduced * ((q11EdgeS003G013082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-732324609727276391739) (8552681560984105566956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P04AtanRatio = N3.frac (-732324609727276391739) (8552681560984105566956) := rfl
  have hInt35 : (8552681560984105566956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8552681560984105566956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-732324609727276391739 : Int) * 8552681560984105566956 = (-732324609727276391739 : Int) * 8552681560984105566956 := rfl
  have hBridge38 : ((q11EdgeS003G013082P04AtanReduced - ((q11EdgeS003G013082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P04AtanReduced * ((q11EdgeS003G013082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P04AtanDown_exact : rdn q11EdgeS003G013082P04AtanRatio = q11EdgeS003G013082P04AtanDown := by
  have hBridge1 : q11EdgeS003G013082P04AtanRatio = N3.frac (-732324609727276391739) (8552681560984105566956) := rfl
  have hInt2 : 0 < (8552681560984105566956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-94145843963 : Int) * 8552681560984105566956 ≤ (-732324609727276391739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3975282521755495544164 rfl
  have hInt4 : (-732324609727276391739 : Int) * 1099511627776 < ((-94145843963 : Int)+1) * 8552681560984105566956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4577399039228610022791 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P04AtanRatio) = N3.frac (-94145843963) 1099511627776 := root129_rdn_cert (-94145843963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94145843963 : Int) * 1099511627776 = (-94145843963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P04AtanRatio) = q11EdgeS003G013082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P04AtanUp_exact : rup q11EdgeS003G013082P04AtanRatio = q11EdgeS003G013082P04AtanUp := by
  have hBridge1 : q11EdgeS003G013082P04AtanRatio = N3.frac (-732324609727276391739) (8552681560984105566956) := rfl
  have hInt2 : 0 < (8552681560984105566956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-94145843962 : Int)-1) * 8552681560984105566956 < (-732324609727276391739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3975282521755495544163 rfl
  have hInt4 : (-732324609727276391739 : Int) * 1099511627776 ≤ (-94145843962 : Int) * 8552681560984105566956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4577399039228610022792 rfl
  have hBridge5 : (rup q11EdgeS003G013082P04AtanRatio) = N3.frac (-94145843962) 1099511627776 := root129_rup_cert (-94145843962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P04AtanUp = N3.frac (-47072921981) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94145843962 : Int) * 549755813888 = (-47072921981 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P04AtanRatio) = q11EdgeS003G013082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P04AtanH0 : Rat := ((8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G013082P04AtanH1 : Rat := ((2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G013082P04AtanH2 : Rat := ((1218049165173334200125356625827222408946095656287790281482593181685359404013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G013082P04AtanH3 : Rat := ((143868537824586300927509247044660245295231148144079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G013082P04AtanH4 : Rat := ((13218413056341371029859615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G013082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P04AtanP1 : Rat := ((8863439935505543545369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G013082P04AtanP2 : Rat := ((78560567490314513923065732098294258161346161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G013082P04AtanP3 : Rat := ((696316871249632176231068529447577236279078459634642236465617478409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G013082P04AtanP4 : Rat := ((6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G013082P04AtanP5 : Rat := ((54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G013082P04AtanP6 : Rat := ((484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G013082P04AtanH6_exact : hsum (-q11EdgeS003G013082P04AtanDown ^ 2) 6 0 = q11EdgeS003G013082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge8 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (-8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P04AtanH5_exact : hsum (-q11EdgeS003G013082P04AtanDown ^ 2) 5 1 = q11EdgeS003G013082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge8 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (-8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8863439935505543545369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH6)) = q11EdgeS003G013082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P04AtanDown ^ 2) 5 0 q11EdgeS003G013082P04AtanH6 q11EdgeS003G013082P04AtanH5 q11EdgeS003G013082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4451de02597e3b3d : q11EdgeS003G013082P04AtanH4 = N3.frac (13218413056341371029859615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanH4_exact : hsum (-q11EdgeS003G013082P04AtanDown ^ 2) 4 2 = q11EdgeS003G013082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge8 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (-8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P04AtanH4 = N3.frac (13218413056341371029859615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4451de02597e3b3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8863439935505543545369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8863439935505543545369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH5) = N3.frac (-8863439935505543545369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8863439935505543545369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13218413056341371029859615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH5)) = N3.frac (13218413056341371029859615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13218413056341371029859615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13218413056341371029859615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH5)) = q11EdgeS003G013082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P04AtanDown ^ 2) 4 1 q11EdgeS003G013082P04AtanH5 q11EdgeS003G013082P04AtanH4 q11EdgeS003G013082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_64aba4e9538f4844 : q11EdgeS003G013082P04AtanH3 = N3.frac (143868537824586300927509247044660245295231148144079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanH3_exact : hsum (-q11EdgeS003G013082P04AtanDown ^ 2) 3 3 = q11EdgeS003G013082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge8 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (-8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P04AtanH3 = N3.frac (143868537824586300927509247044660245295231148144079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64aba4e9538f4844
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P04AtanH4 = N3.frac (13218413056341371029859615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4451de02597e3b3d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8863439935505543545369 : Int) * (13218413056341371029859615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-117160610167583996379364484893110521529453372935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH4) = N3.frac (-117160610167583996379364484893110521529453372935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-117160610167583996379364484893110521529453372935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143868537824586300927509247044660245295231148144079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH4)) = N3.frac (143868537824586300927509247044660245295231148144079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143868537824586300927509247044660245295231148144079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143868537824586300927509247044660245295231148144079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH4)) = q11EdgeS003G013082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P04AtanDown ^ 2) 3 2 q11EdgeS003G013082P04AtanH4 q11EdgeS003G013082P04AtanH3 q11EdgeS003G013082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_711e778849f2639e : q11EdgeS003G013082P04AtanH2 = N3.frac (1218049165173334200125356625827222408946095656287790281482593181685359404013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanH2_exact : hsum (-q11EdgeS003G013082P04AtanDown ^ 2) 2 4 = q11EdgeS003G013082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge8 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (-8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P04AtanH2 = N3.frac (1218049165173334200125356625827222408946095656287790281482593181685359404013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_711e778849f2639e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P04AtanH3 = N3.frac (143868537824586300927509247044660245295231148144079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_64aba4e9538f4844
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8863439935505543545369 : Int) * (143868537824586300927509247044660245295231148144079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1275170143617228055173708437524024504470136849402731299135983162085220151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH3) = N3.frac (-1275170143617228055173708437524024504470136849402731299135983162085220151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1275170143617228055173708437524024504470136849402731299135983162085220151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218049165173334200125356625827222408946095656287790281482593181685359404013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH3)) = N3.frac (1218049165173334200125356625827222408946095656287790281482593181685359404013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218049165173334200125356625827222408946095656287790281482593181685359404013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218049165173334200125356625827222408946095656287790281482593181685359404013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH3)) = q11EdgeS003G013082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P04AtanDown ^ 2) 2 3 q11EdgeS003G013082P04AtanH3 q11EdgeS003G013082P04AtanH2 q11EdgeS003G013082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c0296ea69e4554f5 : q11EdgeS003G013082P04AtanH1 = N3.frac (2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanH1_exact : hsum (-q11EdgeS003G013082P04AtanDown ^ 2) 1 5 = q11EdgeS003G013082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge8 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (-8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P04AtanH1 = N3.frac (2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0296ea69e4554f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P04AtanH2 = N3.frac (1218049165173334200125356625827222408946095656287790281482593181685359404013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_711e778849f2639e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8863439935505543545369 : Int) * (1218049165173334200125356625827222408946095656287790281482593181685359404013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10796105614006518439887845976423928062435914671323528214687647750196177773085746010900716866165797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH2) = N3.frac (-10796105614006518439887845976423928062435914671323528214687647750196177773085746010900716866165797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10796105614006518439887845976423928062435914671323528214687647750196177773085746010900716866165797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH2)) = N3.frac (2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH2)) = q11EdgeS003G013082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P04AtanDown ^ 2) 1 4 q11EdgeS003G013082P04AtanH2 q11EdgeS003G013082P04AtanH1 q11EdgeS003G013082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d2fa3b32d0bac59 : q11EdgeS003G013082P04AtanH0 = N3.frac (8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanH0_exact : hsum (-q11EdgeS003G013082P04AtanDown ^ 2) 0 6 = q11EdgeS003G013082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge8 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (-8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P04AtanH0 = N3.frac (8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d2fa3b32d0bac59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P04AtanH1 = N3.frac (2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0296ea69e4554f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8863439935505543545369 : Int) * (2456268920874644626726362224649408764303687808650610421074145409284467605503554089265620493545579483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21770992045621431212098262836246201786933685140722246493662318076724711373265532421979352295863698622209549438033406064227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH1) = N3.frac (-21770992045621431212098262836246201786933685140722246493662318076724711373265532421979352295863698622209549438033406064227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21770992045621431212098262836246201786933685140722246493662318076724711373265532421979352295863698622209549438033406064227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH1)) = N3.frac (8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P04AtanDown ^ 2)) * q11EdgeS003G013082P04AtanH1)) = q11EdgeS003G013082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P04AtanDown ^ 2) 0 5 q11EdgeS003G013082P04AtanH1 q11EdgeS003G013082P04AtanH0 q11EdgeS003G013082P04AtanH1_exact hBridge33
theorem q11EdgeS003G013082P04AtanP0_exact : (q11EdgeS003G013082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_01747a4d385d1bc8 : q11EdgeS003G013082P04AtanP1 = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanP1_exact : (q11EdgeS003G013082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P04AtanP1 = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01747a4d385d1bc8
  have hBridge2 : q11EdgeS003G013082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge10 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8863439935505543545369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P04AtanP0 * (q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8863439935505543545369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8863439935505543545369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P04AtanP0 * (q11EdgeS003G013082P04AtanDown ^ 2)) = q11EdgeS003G013082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04AtanDown ^ 2) 0 q11EdgeS003G013082P04AtanP0 q11EdgeS003G013082P04AtanP1 q11EdgeS003G013082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6298c6020e2f5d5 : q11EdgeS003G013082P04AtanP2 = N3.frac (78560567490314513923065732098294258161346161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanP2_exact : (q11EdgeS003G013082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P04AtanP2 = N3.frac (78560567490314513923065732098294258161346161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6298c6020e2f5d5
  have hBridge2 : q11EdgeS003G013082P04AtanP1 = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01747a4d385d1bc8
  have hBridge3 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge10 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8863439935505543545369 : Int) * (8863439935505543545369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (78560567490314513923065732098294258161346161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P04AtanP1 * (q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (78560567490314513923065732098294258161346161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78560567490314513923065732098294258161346161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (78560567490314513923065732098294258161346161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P04AtanP1 * (q11EdgeS003G013082P04AtanDown ^ 2)) = q11EdgeS003G013082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04AtanDown ^ 2) 1 q11EdgeS003G013082P04AtanP1 q11EdgeS003G013082P04AtanP2 q11EdgeS003G013082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2bf111e6e567f954 : q11EdgeS003G013082P04AtanP3 = N3.frac (696316871249632176231068529447577236279078459634642236465617478409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanP3_exact : (q11EdgeS003G013082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P04AtanP3 = N3.frac (696316871249632176231068529447577236279078459634642236465617478409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bf111e6e567f954
  have hBridge2 : q11EdgeS003G013082P04AtanP2 = N3.frac (78560567490314513923065732098294258161346161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6298c6020e2f5d5
  have hBridge3 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge10 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78560567490314513923065732098294258161346161 : Int) * (8863439935505543545369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (696316871249632176231068529447577236279078459634642236465617478409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P04AtanP2 * (q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (696316871249632176231068529447577236279078459634642236465617478409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696316871249632176231068529447577236279078459634642236465617478409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (696316871249632176231068529447577236279078459634642236465617478409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P04AtanP2 * (q11EdgeS003G013082P04AtanDown ^ 2)) = q11EdgeS003G013082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04AtanDown ^ 2) 2 q11EdgeS003G013082P04AtanP2 q11EdgeS003G013082P04AtanP3 q11EdgeS003G013082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_62757225283219f0 : q11EdgeS003G013082P04AtanP4 = N3.frac (6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanP4_exact : (q11EdgeS003G013082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P04AtanP4 = N3.frac (6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62757225283219f0
  have hBridge2 : q11EdgeS003G013082P04AtanP3 = N3.frac (696316871249632176231068529447577236279078459634642236465617478409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bf111e6e567f954
  have hBridge3 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge10 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (696316871249632176231068529447577236279078459634642236465617478409 : Int) * (8863439935505543545369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P04AtanP3 * (q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P04AtanP3 * (q11EdgeS003G013082P04AtanDown ^ 2)) = q11EdgeS003G013082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04AtanDown ^ 2) 3 q11EdgeS003G013082P04AtanP3 q11EdgeS003G013082P04AtanP4 q11EdgeS003G013082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3178361856030541 : q11EdgeS003G013082P04AtanP5 = N3.frac (54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanP5_exact : (q11EdgeS003G013082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P04AtanP5 = N3.frac (54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3178361856030541
  have hBridge2 : q11EdgeS003G013082P04AtanP4 = N3.frac (6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62757225283219f0
  have hBridge3 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge10 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6171762764400261684659199147436412961577044199179957442130883605199070379319659669437921 : Int) * (8863439935505543545369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P04AtanP4 * (q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P04AtanP4 * (q11EdgeS003G013082P04AtanDown ^ 2)) = q11EdgeS003G013082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04AtanDown ^ 2) 4 q11EdgeS003G013082P04AtanP4 q11EdgeS003G013082P04AtanP5 q11EdgeS003G013082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_63162d70c283d127 : q11EdgeS003G013082P04AtanP6 = N3.frac (484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanP6_exact : (q11EdgeS003G013082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P04AtanP6 = N3.frac (484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_63162d70c283d127
  have hBridge2 : q11EdgeS003G013082P04AtanP5 = N3.frac (54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3178361856030541
  have hBridge3 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94145843963 : Int) * (-94145843963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8863439935505543545369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P04AtanDown ^ 2) = (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanDown) := pow_two q11EdgeS003G013082P04AtanDown
  have hBridge10 : (q11EdgeS003G013082P04AtanDown ^ 2) = N3.frac (8863439935505543545369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54703048558451370569350011139559835732288820490355373142080376330899597572838484165289180402225264157792537849 : Int) * (8863439935505543545369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P04AtanP5 * (q11EdgeS003G013082P04AtanDown ^ 2)) = N3.frac (484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P04AtanP5 * (q11EdgeS003G013082P04AtanDown ^ 2)) = q11EdgeS003G013082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P04AtanDown ^ 2) 5 q11EdgeS003G013082P04AtanP5 q11EdgeS003G013082P04AtanP6 q11EdgeS003G013082P04AtanP5_exact hBridge19
def q11EdgeS003G013082P04AtanSeries : QI := ⟨((-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267 : Rat) / (45045 * 2 ^ 520)), ((-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G013082P04AtanShifted : QI := ⟨((2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G013082P04AtanPositive : QI := ⟨((20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G013082P04AtanValue : QI := ⟨((96979294149 : Rat) / 68719476736), ((775834353193 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_937048f0d9308452 : q11EdgeS003G013082P04AtanSeries.lo = N3.frac (-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96d1823a413505c6 : q11EdgeS003G013082P04AtanSeries.hi = N3.frac (-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanSeries_exact : atser q11EdgeS003G013082P04AtanRatio = q11EdgeS003G013082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P04AtanRatio q11EdgeS003G013082P04AtanDown q11EdgeS003G013082P04AtanUp q11EdgeS003G013082P04AtanH0 q11EdgeS003G013082P04AtanP6 q11EdgeS003G013082P04AtanSeries
    q11EdgeS003G013082P04AtanDown_exact q11EdgeS003G013082P04AtanUp_exact q11EdgeS003G013082P04AtanH0_exact q11EdgeS003G013082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P04AtanDown = N3.frac (-94145843963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P04AtanUp = N3.frac (-47072921981) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G013082P04AtanH0 = N3.frac (8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d2fa3b32d0bac59
  have hBridge7 : q11EdgeS003G013082P04AtanP6 = N3.frac (484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_63162d70c283d127
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-94145843963 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94145843962 rfl
  have hBridge11 : q11EdgeS003G013082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-94145843963 : Int) * (8925724835525516831945661668154189942765496887012537225464572352336619298915089206969741796819813887303194941447536658483613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-840319897622059146765286357104834652576264370624844570853316578867607218966594443665598723265797447860747057828890707600320649690478319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanH0) = N3.frac (-840319897622059146765286357104834652576264370624844570853316578867607218966594443665598723265797447860747057828890707600320649690478319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082P04AtanDown) = N3.frac (94145843963) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-94145843963) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (94145843963 : Int) * (484857185186876832770592646232875935068981423694478637309119104960110502417210426317637376902226828069779714915138601247955581171281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45647288900943101293319860247275597543742044756485976772741197452556782699808227121836997160653667262689909516183262539608103217706401802826603 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082P04AtanDown) * q11EdgeS003G013082P04AtanP6) = N3.frac (45647288900943101293319860247275597543742044756485976772741197452556782699808227121836997160653667262689909516183262539608103217706401802826603) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (45647288900943101293319860247275597543742044756485976772741197452556782699808227121836997160653667262689909516183262539608103217706401802826603 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45647288900943101293319860247275597543742044756485976772741197452556782699808227121836997160653667262689909516183262539608103217706401802826603 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082P04AtanDown) * q11EdgeS003G013082P04AtanP6) / (13 : Rat)) = N3.frac (45647288900943101293319860247275597543742044756485976772741197452556782699808227121836997160653667262689909516183262539608103217706401802826603) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-840319897622059146765286357104834652576264370624844570853316578867607218966594443665598723265797447860747057828890707600320649690478319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45647288900943101293319860247275597543742044756485976772741197452556782699808227121836997160653667262689909516183262539608103217706401802826603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanH0) - (((-q11EdgeS003G013082P04AtanDown) * q11EdgeS003G013082P04AtanP6) / (13 : Rat))) = N3.frac (-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-840319897622059146765286357104834652576264370624844570853316578867607218966594443665598723265797447860747057828890707600320649690478319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45647288900943101293319860247275597543742044756485976772741197452556782699808227121836997160653667262689909516183262539608103217706401802826603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13206497472625820543389722143098795314983847786537658623806223296230157286682954263316352182469677334767986641733940092895778746515516291808947080157875609996477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanH0) + (((-q11EdgeS003G013082P04AtanDown) * q11EdgeS003G013082P04AtanP6) / (13 : Rat))) = N3.frac (-13206497472625820543389722143098795314983847786537658623806223296230157286682954263316352182469677334767986641733940092895778746515516291808947080157875609996477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-47072921981 : Int) * 1099511627776 - (-94145843963 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G013082P04AtanUp - q11EdgeS003G013082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13206497472625820543389722143098795314983847786537658623806223296230157286682954263316352182469677334767986641733940092895778746515516291808947080157875609996477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanH0) + (((-q11EdgeS003G013082P04AtanDown) * q11EdgeS003G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P04AtanUp - q11EdgeS003G013082P04AtanDown)) = N3.frac (-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082P04AtanSeries.lo = N3.frac (-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_937048f0d9308452
  have hBridge53 : q11EdgeS003G013082P04AtanSeries.hi = N3.frac (-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96d1823a413505c6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanH0) - (((-q11EdgeS003G013082P04AtanDown) * q11EdgeS003G013082P04AtanP6) / (13 : Rat))) = q11EdgeS003G013082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082P04AtanDown * q11EdgeS003G013082P04AtanH0) + (((-q11EdgeS003G013082P04AtanDown) * q11EdgeS003G013082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P04AtanUp - q11EdgeS003G013082P04AtanDown)) = q11EdgeS003G013082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3fa48caf96403592 : q11EdgeS003G013082P04AtanShifted.lo = N3.frac (2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9e8d5acdda340ec : q11EdgeS003G013082P04AtanShifted.hi = N3.frac (2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanShifted_exact : atanS q11EdgeS003G013082P04AtanReduced = q11EdgeS003G013082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P04AtanReduced q11EdgeS003G013082P04AtanRatio q11EdgeS003G013082P04AtanIndex q11EdgeS003G013082P04AtanSeries q11EdgeS003G013082P04AtanShifted
    q11EdgeS003G013082P04AtanIndex_exact q11EdgeS003G013082P04AtanRatio_exact q11EdgeS003G013082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082P04AtanSeries.lo = N3.frac (-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_937048f0d9308452
  have hBridge9 : q11EdgeS003G013082P04AtanSeries.hi = N3.frac (-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96d1823a413505c6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13206497472626136879101805678790758021615361406428636756176385744049192383181300481820461853483631665158309971648070533968725896524915775964245785522369198355267 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G013082P04AtanSeries.lo) = N3.frac (2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13206497472485201379940738273036211267767814610295213020469879670739706561436629393341215840111358146355491645893045688783414985187190837744473539346253769018557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G013082P04AtanSeries.hi) = N3.frac (2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082P04AtanShifted.lo = N3.frac (2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fa48caf96403592
  have hBridge21 : q11EdgeS003G013082P04AtanShifted.hi = N3.frac (2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e8d5acdda340ec
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G013082P04AtanSeries.lo) = q11EdgeS003G013082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G013082P04AtanSeries.hi) = q11EdgeS003G013082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2c18ab63ccfb15d5 : q11EdgeS003G013082P04AtanPositive.lo = N3.frac (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbbe68921902965f : q11EdgeS003G013082P04AtanPositive.hi = N3.frac (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P04AtanPositive_exact : atanP q11EdgeS003G013082P04AtanMagnitude = q11EdgeS003G013082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P04AtanMagnitude q11EdgeS003G013082P04AtanReduced q11EdgeS003G013082P04AtanShifted q11EdgeS003G013082P04AtanPositive
    q11EdgeS003G013082P04AtanReduced_exact q11EdgeS003G013082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P04AtanMagnitude = N3.frac (2055473579627276391739) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (2055473579627276391739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1724686337152276391738 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P04AtanShifted.lo = N3.frac (2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fa48caf96403592
  have hBridge24 : q11EdgeS003G013082P04AtanShifted.hi = N3.frac (2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e8d5acdda340ec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2352737701493180690773780050130832953865206629127969493097812405110724943008554031533817151247472168749818536957629046305160594658086049065202704782361169305959714775897379283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P04AtanShifted.hi) = N3.frac (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2352737701479740034162309616289592064462921385366139631153765642033519188355496485395219776706340106250707454425831630990079644523393457067097235448181990538064264460004847149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P04AtanShifted.lo) = N3.frac (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P04AtanPositive.lo = N3.frac (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c18ab63ccfb15d5
  have hBridge46 : q11EdgeS003G013082P04AtanPositive.hi = N3.frac (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbbe68921902965f
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P04AtanShifted.hi) = q11EdgeS003G013082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P04AtanShifted.lo) = q11EdgeS003G013082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P04AtanValue_exact : atanI q11EdgeS003G013082P04AtanArgument = q11EdgeS003G013082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P04AtanArgument q11EdgeS003G013082P04AtanMagnitude q11EdgeS003G013082P04AtanPositive q11EdgeS003G013082P04AtanValue
    q11EdgeS003G013082P04AtanMagnitude_exact q11EdgeS003G013082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P04AtanArgument = N3.frac (2055473579627276391739) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (2055473579627276391739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2055473579627276391739 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P04AtanPositive.lo = N3.frac (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c18ab63ccfb15d5
  have hBridge10 : q11EdgeS003G013082P04AtanPositive.hi = N3.frac (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbbe68921902965f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1551668706384 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13395399965781519959444412722681120363877028532828830869205143019647516069351756734975626258233044061169898634076124463339305039273510688952373739420206300872957197164899991552 rfl
  have hInt13 : (20808635276967316239199188577734565503064226184803957064789969921561892211176147621074788796452415182736858289040224048105068620801646046341901067196253774837525204956248632877 : Int) * 1099511627776 < ((1551668706384 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1349588027486651094030000266678800017282835563572154475022342947941518616553099797496063872648991214716270434576469876521714092837430064056344613106137891127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P04AtanPositive.lo) = N3.frac (1551668706384) 1099511627776 := root129_rdn_cert (1551668706384 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1551668706386 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13428570282830890761728998825238118877037686732006260506223905007525683981016412314242859678941276775081690421704972495077603672698113369483351438626042202013317128443444330495 rfl
  have hInt17 : (20808635276980756895884383951542147247733883493512586528639816005121102892550342597051331344423071527898327822226431639799580416279601610039311632190987657370464247034772885971 : Int) * 1099511627776 ≤ (1551668706386 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1316417710437280291745414164121801504122177364394724838003580960063350704888444218228830451940758500804478646947621844783415459412827383525366913900301989986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G013082P04AtanPositive.hi) = N3.frac (1551668706386) 1099511627776 := root129_rup_cert (1551668706386 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P04AtanValue.lo = N3.frac (96979294149) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G013082P04AtanValue.hi = N3.frac (775834353193) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1551668706384 : Int) * 68719476736 = (96979294149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P04AtanPositive.lo) = q11EdgeS003G013082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1551668706386 : Int) * 549755813888 = (775834353193 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P04AtanPositive.hi) = q11EdgeS003G013082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P04 : EV := ⟨⟨((-246225505539 : Rat) / 549755813888), ((-492451009059 : Rat) / 1099511627776)⟩, ⟨((34145445529 : Rat) / 68719476736), ((546327129707 : Rat) / 1099511627776)⟩, ⟨((96979294149 : Rat) / 68719476736), ((775834353193 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G013082P04AtU_exact : edge q11EdgeS003G013082P04U q11EdgeS003G013082Y = q11EdgeS003G013082P04 := by
  refine q11Edge082_exact q11EdgeS003G013082P04U q11EdgeS003G013082Y q11EdgeS003G013082P04LogArgument q11EdgeS003G013082P04AtanArgument q11EdgeS003G013082P04LogValue q11EdgeS003G013082P04AtanValue q11EdgeS003G013082P04
    q11EdgeS003G013082P04LogArgument_exact q11EdgeS003G013082P04AtanArgument_exact q11EdgeS003G013082P04LogValue_exact q11EdgeS003G013082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P04U = N3.frac (2055473579627276391739) (1266692313233418805000) := rfl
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
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (2055473579627276391739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2055473579627276391739 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P04LogValue.lo = N3.frac (34145445529) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G013082P04LogValue.hi = N3.frac (546327129707) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (34145445529 : Int) * (68719476736 : Int) = (34145445529 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.lo) = N3.frac (34145445529) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (546327129707 : Int) * (1099511627776 : Int) = (546327129707 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.hi) = N3.frac (546327129707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P04AtanValue.lo = N3.frac (96979294149) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G013082P04AtanValue.hi = N3.frac (775834353193) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((34145445529 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-34574031207 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.lo) - (1 : Rat)) = N3.frac (-34574031207) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87046432950913948507942420480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2055473579627276391739 : Int) * (-34574031207 : Int) * (87046432950913948507942420480000 : Int) = (-71066007687197453396398542998973 : Int) * 1266692313233418805000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.lo) - (1 : Rat))) = N3.frac (-71066007687197453396398542998973) (87046432950913948507942420480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (272020102971606089087320064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (96979294149 : Int) * (272020102971606089087320064 : Int) = (100248479027248786808671875 : Int) * 253338462646683761 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P04AtanValue.lo) = N3.frac (100248479027248786808671875) (272020102971606089087320064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (87046432950913948507942420480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (272020102971606089087320064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (87046432950913948507942420480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-71066007687197453396398542998973 : Int) * 272020102971606089087320064 + (100248479027248786808671875 : Int) * 87046432950913948507942420480000) * (87046432950913948507942420480000 : Int) = (-38986494398477841617623542998973 : Int) * 87046432950913948507942420480000 * 272020102971606089087320064 := rfl
  have hBridge57 : ((q11EdgeS003G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P04AtanValue.lo)) = N3.frac (-38986494398477841617623542998973) (87046432950913948507942420480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((546327129707 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-553184498069 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.hi) - (1 : Rat)) = N3.frac (-553184498069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2055473579627276391739 : Int) * (-553184498069 : Int) * (1392742927214623176127078727680000 : Int) = (-1137056120440205594865672133051991 : Int) * 1266692313233418805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1137056120440205594865672133051991) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (775834353193 : Int) * (2176160823772848712698560512 : Int) = (801987832219024004602109375 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P04AtanValue.hi) = N3.frac (801987832219024004602109375) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1392742927214623176127078727680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1137056120440205594865672133051991 : Int) * 2176160823772848712698560512 + (801987832219024004602109375 : Int) * 1392742927214623176127078727680000) * (1392742927214623176127078727680000 : Int) = (-623783907820030231920322133051991 : Int) * 1392742927214623176127078727680000 * 2176160823772848712698560512 := rfl
  have hBridge77 : ((q11EdgeS003G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P04AtanValue.hi)) = N3.frac (-623783907820030231920322133051991) (1392742927214623176127078727680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (87046432950913948507942420480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-492451011078 : Int) * 87046432950913948507942420480000 ≤ (-38986494398477841617623542998973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60631473249095747201482151165952 rfl
  have hInt80 : (-38986494398477841617623542998973 : Int) * 1099511627776 < ((-492451011078 : Int)+1) * 87046432950913948507942420480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26414959701818201306460269314047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P04AtanValue.lo))) = N3.frac (-492451011078) 1099511627776 := root129_rdn_cert (-492451011078 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1392742927214623176127078727680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-492451009059 : Int)-1) * 1392742927214623176127078727680000 < (-623783907820030231920322133051991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343542315197839389801877533097983 rfl
  have hInt84 : (-623783907820030231920322133051991 : Int) * 1099511627776 ≤ (-492451009059 : Int) * 1392742927214623176127078727680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1049200612016783786325201194582016 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P04AtanValue.hi))) = N3.frac (-492451009059) 1099511627776 := root129_rup_cert (-492451009059 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P04.g.lo = N3.frac (-246225505539) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-492451011078 : Int) * 549755813888 = (-246225505539 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P04AtanValue.lo))) = q11EdgeS003G013082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P04.g.hi = N3.frac (-492451009059) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-492451009059 : Int) * 1099511627776 = (-492451009059 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P04AtanValue.hi))) = q11EdgeS003G013082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P04.l.lo = N3.frac (34145445529) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34145445529 : Int) * 68719476736 = (34145445529 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.lo) = q11EdgeS003G013082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P04.l.hi = N3.frac (546327129707) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (546327129707 : Int) * 1099511627776 = (546327129707 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P04LogValue.hi) = q11EdgeS003G013082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P04.a.lo = N3.frac (96979294149) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (96979294149 : Int) * 68719476736 = (96979294149 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G013082P04AtanValue.lo = q11EdgeS003G013082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P04.a.hi = N3.frac (775834353193) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (775834353193 : Int) * 549755813888 = (775834353193 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G013082P04AtanValue.hi = q11EdgeS003G013082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P04_exact : edge (q11EdgeS003G013082X - pinnedEdge 4) q11EdgeS003G013082Y = q11EdgeS003G013082P04 := by
  rw [q11EdgeS003G013082P04U_exact]
  exact q11EdgeS003G013082P04AtU_exact

end Li2Lean.P0.Q11Data
end
