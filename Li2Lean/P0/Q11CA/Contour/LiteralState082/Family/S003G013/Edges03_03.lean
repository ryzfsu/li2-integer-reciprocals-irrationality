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
def q11EdgeS003G013082P03U : Rat := ((553452529695363435591 : Rat) / 316673078308354701250)
def q11EdgeS003G013082P03LogArgument : Rat := ((313148465112710548245316989334918805519281 : Rat) / 100281838525289348816298516782976751562500)
def q11EdgeS003G013082P03AtanArgument : Rat := ((553452529695363435591 : Rat) / 82696810618750000000)
theorem q11EdgeS003G013082P03U_exact : q11EdgeS003G013082X - pinnedEdge 3 = q11EdgeS003G013082P03U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316673078308354701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (20 : Int) * 1266692313233418805000) * (316673078308354701250 : Int) = (553452529695363435591 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 3) = N3.frac (553452529695363435591) (316673078308354701250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P03U = N3.frac (553452529695363435591) (316673078308354701250) := rfl
  have hInt9 : (316673078308354701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316673078308354701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (553452529695363435591 : Int) * 316673078308354701250 = (553452529695363435591 : Int) * 316673078308354701250 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 3) = q11EdgeS003G013082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P03LogArgument_exact : q11EdgeS003G013082P03U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P03LogArgument := by
  have hBridge1 : q11EdgeS003G013082P03U = N3.frac (553452529695363435591) (316673078308354701250) := rfl
  have hInt2 : (316673078308354701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316673078308354701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100281838525289348816298516782976751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (553452529695363435591 : Int) * (553452529695363435591 : Int) * (100281838525289348816298516782976751562500 : Int) = (306309702626197145487465426834918805519281 : Int) * 316673078308354701250 * 316673078308354701250 := rfl
  have hBridge6 : (q11EdgeS003G013082P03U * q11EdgeS003G013082P03U) = N3.frac (306309702626197145487465426834918805519281) (100281838525289348816298516782976751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03U ^ 2) = (q11EdgeS003G013082P03U * q11EdgeS003G013082P03U) := pow_two q11EdgeS003G013082P03U
  have hBridge8 : (q11EdgeS003G013082P03U ^ 2) = N3.frac (306309702626197145487465426834918805519281) (100281838525289348816298516782976751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (100281838525289348816298516782976751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100281838525289348816298516782976751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((306309702626197145487465426834918805519281 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 100281838525289348816298516782976751562500) * (100281838525289348816298516782976751562500 : Int) = (313148465112710548245316989334918805519281 : Int) * 100281838525289348816298516782976751562500 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P03U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (313148465112710548245316989334918805519281) (100281838525289348816298516782976751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P03LogArgument = N3.frac (313148465112710548245316989334918805519281) (100281838525289348816298516782976751562500) := rfl
  have hInt23 : (100281838525289348816298516782976751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (100281838525289348816298516782976751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313148465112710548245316989334918805519281 : Int) * 100281838525289348816298516782976751562500 = (313148465112710548245316989334918805519281 : Int) * 100281838525289348816298516782976751562500 := rfl
  have hBridge26 : ((q11EdgeS003G013082P03U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P03AtanArgument_exact : q11EdgeS003G013082P03U / q11EdgeS003G013082Y = q11EdgeS003G013082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P03U = N3.frac (553452529695363435591) (316673078308354701250) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (316673078308354701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82696810618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (553452529695363435591 : Int) * 253338462646683761 * (82696810618750000000 : Int) = (553452529695363435591 : Int) * 316673078308354701250 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P03U / q11EdgeS003G013082Y) = N3.frac (553452529695363435591) (82696810618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P03AtanArgument = N3.frac (553452529695363435591) (82696810618750000000) := rfl
  have hInt10 : (82696810618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82696810618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (553452529695363435591 : Int) * 82696810618750000000 = (553452529695363435591 : Int) * 82696810618750000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P03U / q11EdgeS003G013082Y) = q11EdgeS003G013082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P03LogK : Int := 2
def q11EdgeS003G013082P03LogDown : Rat := ((214589191619 : Rat) / 274877906944)
def q11EdgeS003G013082P03LogUp : Rat := ((858356766477 : Rat) / 1099511627776)
def q11EdgeS003G013082P03LogY : Rat := ((-60288715325 : Rat) / 489467098563)
theorem q11EdgeS003G013082P03LogK_exact : logRed q11EdgeS003G013082P03LogArgument = q11EdgeS003G013082P03LogK := by
  have hBridge1 : q11EdgeS003G013082P03LogArgument = N3.frac (313148465112710548245316989334918805519281) (100281838525289348816298516782976751562500) := rfl
  have hInt2 : (100281838525289348816298516782976751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-37256978636718413980681434307351252855379 : Int) * 313148465112710548245316989334918805519281 + (116341760845192433238816952988754846823257 : Int) * 100281838525289348816298516782976751562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P03LogArgument.num = (313148465112710548245316989334918805519281 : Int) ∧ q11EdgeS003G013082P03LogArgument.den = (100281838525289348816298516782976751562500 : Nat) := N3.canonical hInt2 (-37256978636718413980681434307351252855379) (116341760845192433238816952988754846823257) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 313148465112710548245316989334918805519281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (313148465112710548245316989334918805519281 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 313148465112710548245316989334918805519281 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 100281838525289348816298516782976751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (100281838525289348816298516782976751562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 100281838525289348816298516782976751562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (100281838525289348816298516782976751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200563677050578697632597033565953503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313148465112710548245316989334918805519281 : Int) * 1 * (200563677050578697632597033565953503125000 : Int) = (313148465112710548245316989334918805519281 : Int) * 100281838525289348816298516782976751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P03LogArgument / pow2z (1 : Int)) = N3.frac (313148465112710548245316989334918805519281) (200563677050578697632597033565953503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (200563677050578697632597033565953503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200563677050578697632597033565953503124999 rfl
  have hInt41 : (4 : Int) * 200563677050578697632597033565953503125000 < (313148465112710548245316989334918805519281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137190687135816854205562833740942404057842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G013082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 313148465112710548245316989334918805519281 : Int) - (Nat.log2 100281838525289348816298516782976751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G013082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G013082P03LogDown_exact : rdn (q11EdgeS003G013082P03LogArgument / pow2z q11EdgeS003G013082P03LogK) = q11EdgeS003G013082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogArgument = N3.frac (313148465112710548245316989334918805519281) (100281838525289348816298516782976751562500) := rfl
  have hInt10 : (100281838525289348816298516782976751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313148465112710548245316989334918805519281 : Int) * 1 * (401127354101157395265194067131907006250000 : Int) = (313148465112710548245316989334918805519281 : Int) * 100281838525289348816298516782976751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P03LogArgument / pow2z q11EdgeS003G013082P03LogK) = N3.frac (313148465112710548245316989334918805519281) (401127354101157395265194067131907006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401127354101157395265194067131907006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (858356766476 : Int) * 401127354101157395265194067131907006250000 ≤ (313148465112710548245316989334918805519281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289402999767251540781238241018702788149056 rfl
  have hInt18 : (313148465112710548245316989334918805519281 : Int) * 1099511627776 < ((858356766476 : Int)+1) * 401127354101157395265194067131907006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111724354333905854483955826113204218100943 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P03LogArgument / pow2z q11EdgeS003G013082P03LogK)) = N3.frac (858356766476) 1099511627776 := root129_rdn_cert (858356766476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P03LogDown = N3.frac (214589191619) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (858356766476 : Int) * 274877906944 = (214589191619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P03LogArgument / pow2z q11EdgeS003G013082P03LogK)) = q11EdgeS003G013082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P03LogUp_exact : rup (q11EdgeS003G013082P03LogArgument / pow2z q11EdgeS003G013082P03LogK) = q11EdgeS003G013082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogArgument = N3.frac (313148465112710548245316989334918805519281) (100281838525289348816298516782976751562500) := rfl
  have hInt10 : (100281838525289348816298516782976751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313148465112710548245316989334918805519281 : Int) * 1 * (401127354101157395265194067131907006250000 : Int) = (313148465112710548245316989334918805519281 : Int) * 100281838525289348816298516782976751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P03LogArgument / pow2z q11EdgeS003G013082P03LogK) = N3.frac (313148465112710548245316989334918805519281) (401127354101157395265194067131907006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401127354101157395265194067131907006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((858356766477 : Int)-1) * 401127354101157395265194067131907006250000 < (313148465112710548245316989334918805519281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289402999767251540781238241018702788149055 rfl
  have hInt18 : (313148465112710548245316989334918805519281 : Int) * 1099511627776 ≤ (858356766477 : Int) * 401127354101157395265194067131907006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111724354333905854483955826113204218100944 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P03LogArgument / pow2z q11EdgeS003G013082P03LogK)) = N3.frac (858356766477) 1099511627776 := root129_rup_cert (858356766477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P03LogUp = N3.frac (858356766477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (858356766477 : Int) * 1099511627776 = (858356766477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P03LogArgument / pow2z q11EdgeS003G013082P03LogK)) = q11EdgeS003G013082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P03LogY_exact : logCoordinate q11EdgeS003G013082P03LogDown = q11EdgeS003G013082P03LogY := by
  have hBridge1 : q11EdgeS003G013082P03LogDown = N3.frac (214589191619) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((214589191619 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-60288715325 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P03LogDown - (1 : Rat)) = N3.frac (-60288715325) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((214589191619 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (489467098563 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P03LogDown + (1 : Rat)) = N3.frac (489467098563) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-60288715325 : Int) * 274877906944 * (489467098563 : Int) = (-60288715325 : Int) * 274877906944 * (489467098563 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P03LogDown - (1 : Rat)) / (q11EdgeS003G013082P03LogDown + (1 : Rat))) = N3.frac (-60288715325) (489467098563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P03LogDown = ((q11EdgeS003G013082P03LogDown - (1 : Rat)) / (q11EdgeS003G013082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P03LogDown = N3.frac (-60288715325) (489467098563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt23 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-60288715325 : Int) * 489467098563 = (-60288715325 : Int) * 489467098563 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P03LogDown = q11EdgeS003G013082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P03LogH0 : Rat := ((20361762635018598924030846798019868277840616269481462155643843036302961704213449091645109727404906484417306392564024916 : Rat) / 20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791)
def q11EdgeS003G013082P03LogH1 : Rat := ((28445569476073884900935852127101194114780880027417493508588094093631632762342683644523210807013 : Rat) / 84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039)
def q11EdgeS003G013082P03LogH2 : Rat := ((356818295845787059588765391945255174672005598329963308042583669651322656 : Rat) / 1764739069962093324585386482870551786833547523266694534682244195654535155)
def q11EdgeS003G013082P03LogH3 : Rat := ((212972226823327442355072451673016029902808849357 : Rat) / 1473206029836128237683204300506862450753268787999)
def q11EdgeS003G013082P03LogH4 : Rat := ((98817444781198041926492 : Rat) / 878452815444165707771553)
def q11EdgeS003G013082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P03LogP1 : Rat := ((3634729195538889855625 : Rat) / 239578040575681556664969)
def q11EdgeS003G013082P03LogP2 : Rat := ((13211256324902785407549447220245533344140625 : Rat) / 57397637526082918351293674045721913665711770961)
def q11EdgeS003G013082P03LogP3 : Rat := ((48019339073871971671191679337972713511860584913921939845947265625 : Rat) / 13751213532172155775990024541848455481819850830649567802718785940165209)
def q11EdgeS003G013082P03LogP4 : Rat := ((174537293682283851826220125354430267965072057921004674038489776013709878589019775390625 : Rat) / 3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521)
def q11EdgeS003G013082P03LogP5 : Rat := ((634395797057342547503440525653208073506038978262034436294929189033593957056482288538120362267398834228515625 : Rat) / 789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849)
def q11EdgeS003G013082P03LogP6 : Rat := ((2305856925091487506011767766808160599242137290646740658257797004631830442086684218942960141597968213810502299122869968414306640625 : Rat) / 189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681)
theorem q11EdgeS003G013082P03LogH6_exact : hsum (q11EdgeS003G013082P03LogY ^ 2) 6 0 = q11EdgeS003G013082P03LogH6 := by
  have hBridge1 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt2 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge6 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge8 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P03LogH5_exact : hsum (q11EdgeS003G013082P03LogY ^ 2) 5 1 = q11EdgeS003G013082P03LogH5 := by
  have hBridge1 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt2 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge6 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge8 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3634729195538889855625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239578040575681556664969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH6)) = q11EdgeS003G013082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 5 0 q11EdgeS003G013082P03LogH6 q11EdgeS003G013082P03LogH5 q11EdgeS003G013082P03LogH6_exact hBridge32
theorem q11EdgeS003G013082P03LogH4_exact : hsum (q11EdgeS003G013082P03LogY ^ 2) 4 2 = q11EdgeS003G013082P03LogH4 := by
  have hBridge1 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt2 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge6 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge8 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogH4 = N3.frac (98817444781198041926492) (878452815444165707771553) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2635358446332497123314659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3634729195538889855625 : Int) * (1 : Int) * (2635358446332497123314659 : Int) = (3634729195538889855625 : Int) * 239578040575681556664969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH5) = N3.frac (3634729195538889855625) (2635358446332497123314659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2635358446332497123314659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (878452815444165707771553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2635358446332497123314659 + (3634729195538889855625 : Int) * 9) * (878452815444165707771553 : Int) = (98817444781198041926492 : Int) * 9 * 2635358446332497123314659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH5)) = N3.frac (98817444781198041926492) (878452815444165707771553) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (878452815444165707771553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (878452815444165707771553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98817444781198041926492 : Int) * 878452815444165707771553 = (98817444781198041926492 : Int) * 878452815444165707771553 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH5)) = q11EdgeS003G013082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 4 1 q11EdgeS003G013082P03LogH5 q11EdgeS003G013082P03LogH4 q11EdgeS003G013082P03LogH5_exact hBridge32
theorem q11EdgeS003G013082P03LogH3_exact : hsum (q11EdgeS003G013082P03LogY ^ 2) 3 3 = q11EdgeS003G013082P03LogH3 := by
  have hBridge1 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt2 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge6 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge8 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogH3 = N3.frac (212972226823327442355072451673016029902808849357) (1473206029836128237683204300506862450753268787999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P03LogH4 = N3.frac (98817444781198041926492) (878452815444165707771553) := rfl
  have hInt19 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (878452815444165707771553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210458004262304033954743471500980350107609826857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3634729195538889855625 : Int) * (98817444781198041926492 : Int) * (210458004262304033954743471500980350107609826857 : Int) = (359174651574772628618425738862239970742717500 : Int) * 239578040575681556664969 * 878452815444165707771553 := rfl
  have hBridge23 : ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH4) = N3.frac (359174651574772628618425738862239970742717500) (210458004262304033954743471500980350107609826857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210458004262304033954743471500980350107609826857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1473206029836128237683204300506862450753268787999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210458004262304033954743471500980350107609826857 + (359174651574772628618425738862239970742717500 : Int) * 7) * (1473206029836128237683204300506862450753268787999 : Int) = (212972226823327442355072451673016029902808849357 : Int) * 7 * 210458004262304033954743471500980350107609826857 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH4)) = N3.frac (212972226823327442355072451673016029902808849357) (1473206029836128237683204300506862450753268787999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1473206029836128237683204300506862450753268787999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1473206029836128237683204300506862450753268787999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212972226823327442355072451673016029902808849357 : Int) * 1473206029836128237683204300506862450753268787999 = (212972226823327442355072451673016029902808849357 : Int) * 1473206029836128237683204300506862450753268787999 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH4)) = q11EdgeS003G013082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 3 2 q11EdgeS003G013082P03LogH4 q11EdgeS003G013082P03LogH3 q11EdgeS003G013082P03LogH4_exact hBridge32
theorem q11EdgeS003G013082P03LogH2_exact : hsum (q11EdgeS003G013082P03LogY ^ 2) 2 4 = q11EdgeS003G013082P03LogH2 := by
  have hBridge1 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt2 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge6 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge8 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogH2 = N3.frac (356818295845787059588765391945255174672005598329963308042583669651322656) (1764739069962093324585386482870551786833547523266694534682244195654535155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P03LogH3 = N3.frac (212972226823327442355072451673016029902808849357) (1473206029836128237683204300506862450753268787999) := rfl
  have hInt19 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1473206029836128237683204300506862450753268787999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (352947813992418664917077296574110357366709504653338906936448839130907031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3634729195538889855625 : Int) * (212972226823327442355072451673016029902808849357 : Int) * (352947813992418664917077296574110357366709504653338906936448839130907031 : Int) = (774096370673678934337619074228963461059218735324880221226966104083125 : Int) * 239578040575681556664969 * 1473206029836128237683204300506862450753268787999 := rfl
  have hBridge23 : ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH3) = N3.frac (774096370673678934337619074228963461059218735324880221226966104083125) (352947813992418664917077296574110357366709504653338906936448839130907031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352947813992418664917077296574110357366709504653338906936448839130907031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1764739069962093324585386482870551786833547523266694534682244195654535155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 352947813992418664917077296574110357366709504653338906936448839130907031 + (774096370673678934337619074228963461059218735324880221226966104083125 : Int) * 5) * (1764739069962093324585386482870551786833547523266694534682244195654535155 : Int) = (356818295845787059588765391945255174672005598329963308042583669651322656 : Int) * 5 * 352947813992418664917077296574110357366709504653338906936448839130907031 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH3)) = N3.frac (356818295845787059588765391945255174672005598329963308042583669651322656) (1764739069962093324585386482870551786833547523266694534682244195654535155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1764739069962093324585386482870551786833547523266694534682244195654535155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1764739069962093324585386482870551786833547523266694534682244195654535155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356818295845787059588765391945255174672005598329963308042583669651322656 : Int) * 1764739069962093324585386482870551786833547523266694534682244195654535155 = (356818295845787059588765391945255174672005598329963308042583669651322656 : Int) * 1764739069962093324585386482870551786833547523266694534682244195654535155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH3)) = q11EdgeS003G013082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 2 3 q11EdgeS003G013082P03LogH3 q11EdgeS003G013082P03LogH2 q11EdgeS003G013082P03LogH3_exact hBridge32
theorem q11EdgeS003G013082P03LogH1_exact : hsum (q11EdgeS003G013082P03LogY ^ 2) 1 5 = q11EdgeS003G013082P03LogH1 := by
  have hBridge1 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt2 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge6 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge8 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogH1 = N3.frac (28445569476073884900935852127101194114780880027417493508588094093631632762342683644523210807013) (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P03LogH2 = N3.frac (356818295845787059588765391945255174672005598329963308042583669651322656) (1764739069962093324585386482870551786833547523266694534682244195654535155) := rfl
  have hInt19 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1764739069962093324585386482870551786833547523266694534682244195654535155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3634729195538889855625 : Int) * (356818295845787059588765391945255174672005598329963308042583669651322656 : Int) * (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 : Int) = (259387575482623040634636997983063975808507679287228426526876567098902648643705176036426308000 : Int) * 239578040575681556664969 * 1764739069962093324585386482870551786833547523266694534682244195654535155 := rfl
  have hBridge23 : ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH2) = N3.frac (259387575482623040634636997983063975808507679287228426526876567098902648643705176036426308000) (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 + (259387575482623040634636997983063975808507679287228426526876567098902648643705176036426308000 : Int) * 3) * (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 : Int) = (28445569476073884900935852127101194114780880027417493508588094093631632762342683644523210807013 : Int) * 3 * 84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH2)) = N3.frac (28445569476073884900935852127101194114780880027417493508588094093631632762342683644523210807013) (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28445569476073884900935852127101194114780880027417493508588094093631632762342683644523210807013 : Int) * 84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 = (28445569476073884900935852127101194114780880027417493508588094093631632762342683644523210807013 : Int) * 84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH2)) = q11EdgeS003G013082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 1 4 q11EdgeS003G013082P03LogH2 q11EdgeS003G013082P03LogH1 q11EdgeS003G013082P03LogH2_exact hBridge32
theorem q11EdgeS003G013082P03LogH0_exact : hsum (q11EdgeS003G013082P03LogY ^ 2) 0 6 = q11EdgeS003G013082P03LogH0 := by
  have hBridge1 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt2 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge6 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge8 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P03LogH0 = N3.frac (20361762635018598924030846798019868277840616269481462155643843036302961704213449091645109727404906484417306392564024916) (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P03LogH1 = N3.frac (28445569476073884900935852127101194114780880027417493508588094093631632762342683644523210807013) (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039) := rfl
  have hInt19 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3634729195538889855625 : Int) * (28445569476073884900935852127101194114780880027417493508588094093631632762342683644523210807013 : Int) * (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 : Int) = (103391941858415632254633587274675749748516157309726132225873587949972371900516514648629384901361823738287675307498125 : Int) * 239578040575681556664969 * 84558545701773785580903645387354390416917117044390795246183652579598190341096935405460353497039 := rfl
  have hBridge23 : ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH1) = N3.frac (103391941858415632254633587274675749748516157309726132225873587949972371900516514648629384901361823738287675307498125) (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 + (103391941858415632254633587274675749748516157309726132225873587949972371900516514648629384901361823738287675307498125 : Int) * 1) * (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 : Int) = (20361762635018598924030846798019868277840616269481462155643843036302961704213449091645109727404906484417306392564024916 : Int) * 1 * 20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH1)) = N3.frac (20361762635018598924030846798019868277840616269481462155643843036302961704213449091645109727404906484417306392564024916) (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20361762635018598924030846798019868277840616269481462155643843036302961704213449091645109727404906484417306392564024916 : Int) * 20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 = (20361762635018598924030846798019868277840616269481462155643843036302961704213449091645109727404906484417306392564024916 : Int) * 20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P03LogY ^ 2) * q11EdgeS003G013082P03LogH1)) = q11EdgeS003G013082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 0 5 q11EdgeS003G013082P03LogH1 q11EdgeS003G013082P03LogH0 q11EdgeS003G013082P03LogH1_exact hBridge32
theorem q11EdgeS003G013082P03LogP0_exact : (q11EdgeS003G013082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P03LogP0 := by
  have hBridge1 : q11EdgeS003G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P03LogP1_exact : (q11EdgeS003G013082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P03LogP1 := by
  have hBridge1 : q11EdgeS003G013082P03LogP1 = N3.frac (3634729195538889855625) (239578040575681556664969) := rfl
  have hBridge2 : q11EdgeS003G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt4 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge8 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge10 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3634729195538889855625 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 1 * 239578040575681556664969 := rfl
  have hBridge15 : (q11EdgeS003G013082P03LogP0 * (q11EdgeS003G013082P03LogY ^ 2)) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3634729195538889855625 : Int) * 239578040575681556664969 = (3634729195538889855625 : Int) * 239578040575681556664969 := rfl
  have hBridge19 : (q11EdgeS003G013082P03LogP0 * (q11EdgeS003G013082P03LogY ^ 2)) = q11EdgeS003G013082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 0 q11EdgeS003G013082P03LogP0 q11EdgeS003G013082P03LogP1 q11EdgeS003G013082P03LogP0_exact hBridge19
theorem q11EdgeS003G013082P03LogP2_exact : (q11EdgeS003G013082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P03LogP2 := by
  have hBridge1 : q11EdgeS003G013082P03LogP2 = N3.frac (13211256324902785407549447220245533344140625) (57397637526082918351293674045721913665711770961) := rfl
  have hBridge2 : q11EdgeS003G013082P03LogP1 = N3.frac (3634729195538889855625) (239578040575681556664969) := rfl
  have hBridge3 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt4 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge8 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge10 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge9.trans hBridge8
  have hInt11 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57397637526082918351293674045721913665711770961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3634729195538889855625 : Int) * (3634729195538889855625 : Int) * (57397637526082918351293674045721913665711770961 : Int) = (13211256324902785407549447220245533344140625 : Int) * 239578040575681556664969 * 239578040575681556664969 := rfl
  have hBridge15 : (q11EdgeS003G013082P03LogP1 * (q11EdgeS003G013082P03LogY ^ 2)) = N3.frac (13211256324902785407549447220245533344140625) (57397637526082918351293674045721913665711770961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57397637526082918351293674045721913665711770961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57397637526082918351293674045721913665711770961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13211256324902785407549447220245533344140625 : Int) * 57397637526082918351293674045721913665711770961 = (13211256324902785407549447220245533344140625 : Int) * 57397637526082918351293674045721913665711770961 := rfl
  have hBridge19 : (q11EdgeS003G013082P03LogP1 * (q11EdgeS003G013082P03LogY ^ 2)) = q11EdgeS003G013082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 1 q11EdgeS003G013082P03LogP1 q11EdgeS003G013082P03LogP2 q11EdgeS003G013082P03LogP1_exact hBridge19
theorem q11EdgeS003G013082P03LogP3_exact : (q11EdgeS003G013082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P03LogP3 := by
  have hBridge1 : q11EdgeS003G013082P03LogP3 = N3.frac (48019339073871971671191679337972713511860584913921939845947265625) (13751213532172155775990024541848455481819850830649567802718785940165209) := rfl
  have hBridge2 : q11EdgeS003G013082P03LogP2 = N3.frac (13211256324902785407549447220245533344140625) (57397637526082918351293674045721913665711770961) := rfl
  have hBridge3 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt4 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge8 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge10 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge9.trans hBridge8
  have hInt11 : (57397637526082918351293674045721913665711770961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13751213532172155775990024541848455481819850830649567802718785940165209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13211256324902785407549447220245533344140625 : Int) * (3634729195538889855625 : Int) * (13751213532172155775990024541848455481819850830649567802718785940165209 : Int) = (48019339073871971671191679337972713511860584913921939845947265625 : Int) * 57397637526082918351293674045721913665711770961 * 239578040575681556664969 := rfl
  have hBridge15 : (q11EdgeS003G013082P03LogP2 * (q11EdgeS003G013082P03LogY ^ 2)) = N3.frac (48019339073871971671191679337972713511860584913921939845947265625) (13751213532172155775990024541848455481819850830649567802718785940165209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13751213532172155775990024541848455481819850830649567802718785940165209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13751213532172155775990024541848455481819850830649567802718785940165209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48019339073871971671191679337972713511860584913921939845947265625 : Int) * 13751213532172155775990024541848455481819850830649567802718785940165209 = (48019339073871971671191679337972713511860584913921939845947265625 : Int) * 13751213532172155775990024541848455481819850830649567802718785940165209 := rfl
  have hBridge19 : (q11EdgeS003G013082P03LogP2 * (q11EdgeS003G013082P03LogY ^ 2)) = q11EdgeS003G013082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 2 q11EdgeS003G013082P03LogP2 q11EdgeS003G013082P03LogP3 q11EdgeS003G013082P03LogP2_exact hBridge19
theorem q11EdgeS003G013082P03LogP4_exact : (q11EdgeS003G013082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P03LogP4 := by
  have hBridge1 : q11EdgeS003G013082P03LogP4 = N3.frac (174537293682283851826220125354430267965072057921004674038489776013709878589019775390625) (3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521) := rfl
  have hBridge2 : q11EdgeS003G013082P03LogP3 = N3.frac (48019339073871971671191679337972713511860584913921939845947265625) (13751213532172155775990024541848455481819850830649567802718785940165209) := rfl
  have hBridge3 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt4 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge8 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge10 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge9.trans hBridge8
  have hInt11 : (13751213532172155775990024541848455481819850830649567802718785940165209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48019339073871971671191679337972713511860584913921939845947265625 : Int) * (3634729195538889855625 : Int) * (3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521 : Int) = (174537293682283851826220125354430267965072057921004674038489776013709878589019775390625 : Int) * 13751213532172155775990024541848455481819850830649567802718785940165209 * 239578040575681556664969 := rfl
  have hBridge15 : (q11EdgeS003G013082P03LogP3 * (q11EdgeS003G013082P03LogY ^ 2)) = N3.frac (174537293682283851826220125354430267965072057921004674038489776013709878589019775390625) (3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174537293682283851826220125354430267965072057921004674038489776013709878589019775390625 : Int) * 3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521 = (174537293682283851826220125354430267965072057921004674038489776013709878589019775390625 : Int) * 3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521 := rfl
  have hBridge19 : (q11EdgeS003G013082P03LogP3 * (q11EdgeS003G013082P03LogY ^ 2)) = q11EdgeS003G013082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 3 q11EdgeS003G013082P03LogP3 q11EdgeS003G013082P03LogP4 q11EdgeS003G013082P03LogP3_exact hBridge19
theorem q11EdgeS003G013082P03LogP5_exact : (q11EdgeS003G013082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P03LogP5 := by
  have hBridge1 : q11EdgeS003G013082P03LogP5 = N3.frac (634395797057342547503440525653208073506038978262034436294929189033593957056482288538120362267398834228515625) (789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849) := rfl
  have hBridge2 : q11EdgeS003G013082P03LogP4 = N3.frac (174537293682283851826220125354430267965072057921004674038489776013709878589019775390625) (3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521) := rfl
  have hBridge3 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt4 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge8 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge10 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge9.trans hBridge8
  have hInt11 : (3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174537293682283851826220125354430267965072057921004674038489776013709878589019775390625 : Int) * (3634729195538889855625 : Int) * (789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849 : Int) = (634395797057342547503440525653208073506038978262034436294929189033593957056482288538120362267398834228515625 : Int) * 3294488793575602035619622547559261964295472092638602412188973477127202221081698782030922863521 * 239578040575681556664969 := rfl
  have hBridge15 : (q11EdgeS003G013082P03LogP4 * (q11EdgeS003G013082P03LogY ^ 2)) = N3.frac (634395797057342547503440525653208073506038978262034436294929189033593957056482288538120362267398834228515625) (789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (634395797057342547503440525653208073506038978262034436294929189033593957056482288538120362267398834228515625 : Int) * 789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849 = (634395797057342547503440525653208073506038978262034436294929189033593957056482288538120362267398834228515625 : Int) * 789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849 := rfl
  have hBridge19 : (q11EdgeS003G013082P03LogP4 * (q11EdgeS003G013082P03LogY ^ 2)) = q11EdgeS003G013082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 4 q11EdgeS003G013082P03LogP4 q11EdgeS003G013082P03LogP5 q11EdgeS003G013082P03LogP4_exact hBridge19
theorem q11EdgeS003G013082P03LogP6_exact : (q11EdgeS003G013082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P03LogP6 := by
  have hBridge1 : q11EdgeS003G013082P03LogP6 = N3.frac (2305856925091487506011767766808160599242137290646740658257797004631830442086684218942960141597968213810502299122869968414306640625) (189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681) := rfl
  have hBridge2 : q11EdgeS003G013082P03LogP5 = N3.frac (634395797057342547503440525653208073506038978262034436294929189033593957056482288538120362267398834228515625) (789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849) := rfl
  have hBridge3 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hInt4 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge8 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge10 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge9.trans hBridge8
  have hInt11 : (789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (634395797057342547503440525653208073506038978262034436294929189033593957056482288538120362267398834228515625 : Int) * (3634729195538889855625 : Int) * (189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681 : Int) = (2305856925091487506011767766808160599242137290646740658257797004631830442086684218942960141597968213810502299122869968414306640625 : Int) * 789287169863383764614657657561501007588003900474223481431868939546220363596607762740122610746891350416065664308695849 * 239578040575681556664969 := rfl
  have hBridge15 : (q11EdgeS003G013082P03LogP5 * (q11EdgeS003G013082P03LogY ^ 2)) = N3.frac (2305856925091487506011767766808160599242137290646740658257797004631830442086684218942960141597968213810502299122869968414306640625) (189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2305856925091487506011767766808160599242137290646740658257797004631830442086684218942960141597968213810502299122869968414306640625 : Int) * 189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681 = (2305856925091487506011767766808160599242137290646740658257797004631830442086684218942960141597968213810502299122869968414306640625 : Int) * 189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681 := rfl
  have hBridge19 : (q11EdgeS003G013082P03LogP5 * (q11EdgeS003G013082P03LogY ^ 2)) = q11EdgeS003G013082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03LogY ^ 2) 5 q11EdgeS003G013082P03LogP5 q11EdgeS003G013082P03LogP6 q11EdgeS003G013082P03LogP5_exact hBridge19
def q11EdgeS003G013082P03LogPositive : QI := ⟨((1252005974583 : Rat) / 1099511627776), ((19562593353 : Rat) / 17179869184)⟩
theorem q11EdgeS003G013082P03LogPositive_exact : logPos q11EdgeS003G013082P03LogArgument q11EdgeS003G013082P03LogK = q11EdgeS003G013082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P03LogArgument q11EdgeS003G013082P03LogK q11EdgeS003G013082P03LogDown q11EdgeS003G013082P03LogUp q11EdgeS003G013082P03LogY q11EdgeS003G013082P03LogH0 q11EdgeS003G013082P03LogP6 q11EdgeS003G013082P03LogPositive
    q11EdgeS003G013082P03LogDown_exact q11EdgeS003G013082P03LogUp_exact q11EdgeS003G013082P03LogY_exact q11EdgeS003G013082P03LogH0_exact q11EdgeS003G013082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P03LogDown = N3.frac (214589191619) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G013082P03LogUp = N3.frac (858356766477) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P03LogY = N3.frac (-60288715325) (489467098563) := rfl
  have hBridge7 : q11EdgeS003G013082P03LogH0 = N3.frac (20361762635018598924030846798019868277840616269481462155643843036302961704213449091645109727404906484417306392564024916) (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791) := rfl
  have hBridge8 : q11EdgeS003G013082P03LogP6 = N3.frac (2305856925091487506011767766808160599242137290646740658257797004631830442086684218942960141597968213810502299122869968414306640625) (189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (214589191619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214589191618 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (489467098563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489467098562 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-60288715325 : Int) * 1 < (0 : Int) * 489467098563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60288715324 rfl
  have hBridge16 : q11EdgeS003G013082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082P03LogY) = N3.frac (60288715325) (489467098563) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-60288715325) (489467098563))
  have hInt18 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-60288715325 : Int) * (20361762635018598924030846798019868277840616269481462155643843036302961704213449091645109727404906484417306392564024916 : Int) * (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 : Int) = (-1227584511017858186611247024124507612296730919993331357266372494904652898639701485322571856283902758047281533604595194996931037700 : Int) * 489467098563 * 20258370693160183291776213210745192528092100112171736023417969448352989332312932576996480342503544660679018717256526791 := rfl
  have hBridge22 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0) = N3.frac (-1227584511017858186611247024124507612296730919993331357266372494904652898639701485322571856283902758047281533604595194996931037700) (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1227584511017858186611247024124507612296730919993331357266372494904652898639701485322571856283902758047281533604595194996931037700 : Int) * (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 : Int) = (-2455169022035716373222494048249015224593461839986662714532744989809305797279402970645143712567805516094563067209190389993862075400 : Int) * 1 * 9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) = N3.frac (-2455169022035716373222494048249015224593461839986662714532744989809305797279402970645143712567805516094563067209190389993862075400) (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92556208604847211216388577795520583392049604754032259279958771081905559968538645575536489257534972370268613859459972875951130186624087581533741857440403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60288715325 : Int) * (2305856925091487506011767766808160599242137290646740658257797004631830442086684218942960141597968213810502299122869968414306640625 : Int) * (92556208604847211216388577795520583392049604754032259279958771081905559968538645575536489257534972370268613859459972875951130186624087581533741857440403 : Int) = (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125 : Int) * 489467098563 * 189095873607394616696841609964963890140323455622813188077281031450241297448869168141355126578808441392723523482586829881780419412750214013681 := rfl
  have hBridge32 : ((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) = N3.frac (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125) (92556208604847211216388577795520583392049604754032259279958771081905559968538645575536489257534972370268613859459972875951130186624087581533741857440403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (489467098563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-60288715325 : Int) * (-60288715325 : Int) * (239578040575681556664969 : Int) = (3634729195538889855625 : Int) * 489467098563 * 489467098563 := rfl
  have hBridge37 : (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) = N3.frac (3634729195538889855625) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082P03LogY ^ 2) = (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogY) := pow_two q11EdgeS003G013082P03LogY
  have hBridge39 : (q11EdgeS003G013082P03LogY ^ 2) = N3.frac (3634729195538889855625) (239578040575681556664969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 239578040575681556664969 - (3634729195538889855625 : Int) * 1) * (239578040575681556664969 : Int) = (235943311380142666809344 : Int) * 1 * 239578040575681556664969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2)) = N3.frac (235943311380142666809344) (239578040575681556664969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (92556208604847211216388577795520583392049604754032259279958771081905559968538645575536489257534972370268613859459972875951130186624087581533741857440403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239578040575681556664969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (91152003307750486960254897813722586137392365650721667286780437198364698957326507567804767412719236001068928129669286490904832818962570880037537372438528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (235943311380142666809344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125 : Int) * 239578040575681556664969 * (91152003307750486960254897813722586137392365650721667286780437198364698957326507567804767412719236001068928129669286490904832818962570880037537372438528 : Int) = (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125 : Int) * 92556208604847211216388577795520583392049604754032259279958771081905559968538645575536489257534972370268613859459972875951130186624087581533741857440403 * (235943311380142666809344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))) = N3.frac (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125) (91152003307750486960254897813722586137392365650721667286780437198364698957326507567804767412719236001068928129669286490904832818962570880037537372438528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (91152003307750486960254897813722586137392365650721667286780437198364698957326507567804767412719236001068928129669286490904832818962570880037537372438528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125 : Int) * (45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264 : Int) = (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125 : Int) * 1 * 91152003307750486960254897813722586137392365650721667286780437198364698957326507567804767412719236001068928129669286490904832818962570880037537372438528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2)))) = N3.frac (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125) (45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G013082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G013082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G013082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((858356766477 : Int) * 274877906944 - (214589191619 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G013082P03LogUp - q11EdgeS003G013082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (858356766476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (214589191619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (858356766476 : Int) = (1 : Int) * 1099511627776 * (214589191619 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082P03LogUp - q11EdgeS003G013082P03LogDown) / q11EdgeS003G013082P03LogDown) = N3.frac (1) (858356766476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2455169022035716373222494048249015224593461839986662714532744989809305797279402970645143712567805516094563067209190389993862075400 : Int) * 45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264 - (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125 : Int) * 9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333) * (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) = (-78992823963298581088437317196377591435482146040900824107695734062663066744422579389585739702863082064804826637934333064878166937842110765457464474529275 : Int) * 9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 * 45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) = N3.frac (-78992823963298581088437317196377591435482146040900824107695734062663066744422579389585739702863082064804826637934333064878166937842110765457464474529275) (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-78992823963298581088437317196377591435482146040900824107695734062663066744422579389585739702863082064804826637934333064878166937842110765457464474529275 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848) * (152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 : Int) = (173225142814067760012349673068694452052623940397506007104017100795521195687190098656660906538946908984662314892173269134419785849678353469697031243788834959960379172041 : Int) * 319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) + ((q11EdgeS003G013082P03LogK : Rat) * L2.lo)) = N3.frac (173225142814067760012349673068694452052623940397506007104017100795521195687190098656660906538946908984662314892173269134419785849678353469697031243788834959960379172041) (152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2455169022035716373222494048249015224593461839986662714532744989809305797279402970645143712567805516094563067209190389993862075400 : Int) * 45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264 + (139017151737020539830737692993108178254590625860368132684807434073886131956633003849022096389621596240820106607076704722721874713897705078125 : Int) * 9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333) * (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) = (-78992823961352340964119029638747263733578631545336555345650580205075762667388173542192877648976772715350124290562851572379093071724004519462896603435525 : Int) * 9915805924794826065222973538962719841826067111946026472157140928122315367534901730424309830308274492605449644985522227765447101333 * 45576001653875243480127448906861293068696182825360833643390218599182349478663253783902383706359618000534464064834643245452416409481285440018768686219264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) = N3.frac (-78992823961352340964119029638747263733578631545336555345650580205075762667388173542192877648976772715350124290562851572379093071724004519462896603435525) (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (858356766476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-78992823961352340964119029638747263733578631545336555345650580205075762667388173542192877648976772715350124290562851572379093071724004519462896603435525 : Int) * 858356766476 + (1 : Int) * 319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848) * (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) = (-78992823960980663330718504721276941979707635791295654244564534928435193868617423597250094029450260259281364885088541171885237406021601682002155660841477 : Int) * 319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 * 858356766476 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) + ((q11EdgeS003G013082P03LogUp - q11EdgeS003G013082P03LogDown) / q11EdgeS003G013082P03LogDown)) = N3.frac (-78992823960980663330718504721276941979707635791295654244564534928435193868617423597250094029450260259281364885088541171885237406021601682002155660841477) (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-78992823960980663330718504721276941979707635791295654244564534928435193868617423597250094029450260259281364885088541171885237406021601682002155660841477 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848) * (152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 : Int) = (173225142815173029329193123852545552432804439729123947990558918314605613291070322337502447145500037874937361777060404899972503072239328586851935916135205655150934154039 : Int) * 319032011577126704360892142348029051480873279777525835503731530194276446350642776487316685944517326003741248453842502718166914866368998080131380803534848 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) + ((q11EdgeS003G013082P03LogUp - q11EdgeS003G013082P03LogDown) / q11EdgeS003G013082P03LogDown)) + ((q11EdgeS003G013082P03LogK : Rat) * L2.hi)) = N3.frac (173225142815173029329193123852545552432804439729123947990558918314605613291070322337502447145500037874937361777060404899972503072239328586851935916135205655150934154039) (152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1252005974583 : Int) * 152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 ≤ (173225142814067760012349673068694452052623940397506007104017100795521195687190098656660906538946908984662314892173269134419785849678353469697031243788834959960379172041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31680234067490248642144631423028936117539505647153898967458433841268979621355943261014908699943277540633391479448984297290258470102678168480678648652287916967058210816 rfl
  have hInt115 : (173225142814067760012349673068694452052623940397506007104017100795521195687190098656660906538946908984662314892173269134419785849678353469697031243788834959960379172041 : Int) * 1099511627776 < ((1252005974583 : Int)+1) * 152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120446083708773324222813245902042900106479201522152777660526342748256455993536432917400716845805111705230164645163109970634486549032319237587827975347712083032941789183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) + ((q11EdgeS003G013082P03LogK : Rat) * L2.lo))) = N3.frac (1252005974583) 1099511627776 := root129_rdn_cert (1252005974583 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1252005974592 : Int)-1) * 152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 < (173225142815173029329193123852545552432804439729123947990558918314605613291070322337502447145500037874937361777060404899972503072239328586851935916135205655150934154039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29926157550791731239548125843487515125112056179638797845642165924359807759281551664523023106205460330697682107728251871739720793844237153598602011524130674414414987263 rfl
  have hInt119 : (173225142815173029329193123852545552432804439729123947990558918314605613291070322337502447145500037874937361777060404899972503072239328586851935916135205655150934154039 : Int) * 1099511627776 ≤ (1252005974592 : Int) * 152126317776263572864957877325071836224018707169306676627984776589525435614892376178415625545748389245863556124612094267924745019134997406068506624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122200160225471841625409751481584321098906650989667878782342610665165627855610824513892602439542928915165874016883842396185024225290760252469904612475869325585585012736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) + ((q11EdgeS003G013082P03LogUp - q11EdgeS003G013082P03LogDown) / q11EdgeS003G013082P03LogDown)) + ((q11EdgeS003G013082P03LogK : Rat) * L2.hi))) = N3.frac (1252005974592) 1099511627776 := root129_rup_cert (1252005974592 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082P03LogPositive.lo = N3.frac (1252005974583) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G013082P03LogPositive.hi = N3.frac (19562593353) (17179869184) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1252005974583 : Int) * 1099511627776 = (1252005974583 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) + ((q11EdgeS003G013082P03LogK : Rat) * L2.lo))) = q11EdgeS003G013082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1252005974592 : Int) * 17179869184 = (19562593353 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082P03LogY * q11EdgeS003G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P03LogY) * q11EdgeS003G013082P03LogP6) / ((1 : Rat) - (q11EdgeS003G013082P03LogY ^ 2))))) + ((q11EdgeS003G013082P03LogUp - q11EdgeS003G013082P03LogDown) / q11EdgeS003G013082P03LogDown)) + ((q11EdgeS003G013082P03LogK : Rat) * L2.hi))) = q11EdgeS003G013082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082P03LogValue : QI := ⟨((1252005974583 : Rat) / 1099511627776), ((19562593353 : Rat) / 17179869184)⟩
theorem q11EdgeS003G013082P03LogValue_exact : logI q11EdgeS003G013082P03LogArgument = q11EdgeS003G013082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P03LogArgument q11EdgeS003G013082P03LogK q11EdgeS003G013082P03LogPositive q11EdgeS003G013082P03LogValue q11EdgeS003G013082P03LogK_exact q11EdgeS003G013082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P03LogArgument = N3.frac (313148465112710548245316989334918805519281) (100281838525289348816298516782976751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (100281838525289348816298516782976751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100281838525289348816298516782976751562499 rfl
  have hInt7 : (0 : Int) * 100281838525289348816298516782976751562500 < (313148465112710548245316989334918805519281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313148465112710548245316989334918805519280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P03LogPositive.lo = N3.frac (1252005974583) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G013082P03LogPositive.hi = N3.frac (19562593353) (17179869184) := rfl
  have hBridge11 : q11EdgeS003G013082P03LogValue.lo = N3.frac (1252005974583) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G013082P03LogValue.hi = N3.frac (19562593353) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1252005974583 : Int) * 1099511627776 = (1252005974583 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G013082P03LogPositive.lo = q11EdgeS003G013082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19562593353 : Int) * 17179869184 = (19562593353 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS003G013082P03LogPositive.hi = q11EdgeS003G013082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P03AtanMagnitude : Rat := ((553452529695363435591 : Rat) / 82696810618750000000)
def q11EdgeS003G013082P03AtanReduced : Rat := ((82696810618750000000 : Rat) / 553452529695363435591)
def q11EdgeS003G013082P03AtanRatio : Rat := ((-222665287220363435591 : Rat) / 2296506929400203742364)
def q11EdgeS003G013082P03AtanDown : Rat := ((-106606720523 : Rat) / 1099511627776)
def q11EdgeS003G013082P03AtanUp : Rat := ((-53303360261 : Rat) / 549755813888)
def q11EdgeS003G013082P03AtanIndex : Nat := 1
theorem q11EdgeS003G013082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P03AtanArgument = q11EdgeS003G013082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P03AtanArgument = N3.frac (553452529695363435591) (82696810618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82696810618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82696810618749999999 rfl
  have hInt5 : (0 : Int) * 82696810618750000000 ≤ (553452529695363435591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553452529695363435591 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P03AtanMagnitude = N3.frac (553452529695363435591) (82696810618750000000) := rfl
  have hInt8 : (82696810618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82696810618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (553452529695363435591 : Int) * 82696810618750000000 = (553452529695363435591 : Int) * 82696810618750000000 := rfl
  have hBridge11 : q11EdgeS003G013082P03AtanArgument = q11EdgeS003G013082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P03AtanMagnitude = q11EdgeS003G013082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P03AtanMagnitude = N3.frac (553452529695363435591) (82696810618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82696810618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82696810618749999999 rfl
  have hInt5 : (1 : Int) * 82696810618750000000 < (553452529695363435591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470755719076613435590 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82696810618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82696810618750000000 * (553452529695363435591 : Int) = (82696810618750000000 : Int) * 1 * (553452529695363435591 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P03AtanMagnitude) = N3.frac (82696810618750000000) (553452529695363435591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P03AtanReduced = N3.frac (82696810618750000000) (553452529695363435591) := rfl
  have hInt14 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82696810618750000000 : Int) * 553452529695363435591 = (82696810618750000000 : Int) * 553452529695363435591 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P03AtanMagnitude) = q11EdgeS003G013082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P03AtanIndex_exact : atIdx q11EdgeS003G013082P03AtanReduced = q11EdgeS003G013082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P03AtanReduced = N3.frac (82696810618750000000) (553452529695363435591) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (553452529695363435591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553452529695363435590 rfl
  have hInt12 : (1 : Int) * 553452529695363435591 ≤ (82696810618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108121955254636564409 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (553452529695363435591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553452529695363435590 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (82696810618750000000 : Int) * 8 < (3 : Int) * 553452529695363435591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998783104136090306772 rfl
  have hBridge25 : q11EdgeS003G013082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G013082P03AtanIndex]
theorem q11EdgeS003G013082P03AtanRatio_exact : (q11EdgeS003G013082P03AtanReduced - (q11EdgeS003G013082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P03AtanReduced * ((q11EdgeS003G013082P03AtanIndex : Rat) / 4)) = q11EdgeS003G013082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P03AtanReduced = N3.frac (82696810618750000000) (553452529695363435591) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G013082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G013082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2213810118781453742364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82696810618750000000 : Int) * 4 - (1 : Int) * 553452529695363435591) * (2213810118781453742364 : Int) = (-222665287220363435591 : Int) * 553452529695363435591 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082P03AtanReduced - ((q11EdgeS003G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-222665287220363435591) (2213810118781453742364) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82696810618750000000 : Int) * (1 : Int) * (553452529695363435591 : Int) = (20674202654687500000 : Int) * 553452529695363435591 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082P03AtanReduced * ((q11EdgeS003G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (20674202654687500000) (553452529695363435591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 553452529695363435591 + (20674202654687500000 : Int) * 1) * (553452529695363435591 : Int) = (574126732350050935591 : Int) * 1 * 553452529695363435591 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P03AtanReduced * ((q11EdgeS003G013082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (574126732350050935591) (553452529695363435591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2213810118781453742364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (553452529695363435591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2296506929400203742364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (574126732350050935591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-222665287220363435591 : Int) * 553452529695363435591 * (2296506929400203742364 : Int) = (-222665287220363435591 : Int) * 2213810118781453742364 * (574126732350050935591 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P03AtanReduced - ((q11EdgeS003G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P03AtanReduced * ((q11EdgeS003G013082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-222665287220363435591) (2296506929400203742364) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P03AtanRatio = N3.frac (-222665287220363435591) (2296506929400203742364) := rfl
  have hInt35 : (2296506929400203742364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2296506929400203742364 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-222665287220363435591 : Int) * 2296506929400203742364 = (-222665287220363435591 : Int) * 2296506929400203742364 := rfl
  have hBridge38 : ((q11EdgeS003G013082P03AtanReduced - ((q11EdgeS003G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P03AtanReduced * ((q11EdgeS003G013082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P03AtanDown_exact : rdn q11EdgeS003G013082P03AtanRatio = q11EdgeS003G013082P03AtanDown := by
  have hBridge1 : q11EdgeS003G013082P03AtanRatio = N3.frac (-222665287220363435591) (2296506929400203742364) := rfl
  have hInt2 : 0 < (2296506929400203742364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-106606720523 : Int) * 2296506929400203742364 ≤ (-222665287220363435591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 828040900485500760756 rfl
  have hInt4 : (-222665287220363435591 : Int) * 1099511627776 < ((-106606720523 : Int)+1) * 2296506929400203742364 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468466028914702981607 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P03AtanRatio) = N3.frac (-106606720523) 1099511627776 := root129_rdn_cert (-106606720523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106606720523 : Int) * 1099511627776 = (-106606720523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P03AtanRatio) = q11EdgeS003G013082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P03AtanUp_exact : rup q11EdgeS003G013082P03AtanRatio = q11EdgeS003G013082P03AtanUp := by
  have hBridge1 : q11EdgeS003G013082P03AtanRatio = N3.frac (-222665287220363435591) (2296506929400203742364) := rfl
  have hInt2 : 0 < (2296506929400203742364 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-106606720522 : Int)-1) * 2296506929400203742364 < (-222665287220363435591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 828040900485500760755 rfl
  have hInt4 : (-222665287220363435591 : Int) * 1099511627776 ≤ (-106606720522 : Int) * 2296506929400203742364 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1468466028914702981608 rfl
  have hBridge5 : (rup q11EdgeS003G013082P03AtanRatio) = N3.frac (-106606720522) 1099511627776 := root129_rup_cert (-106606720522 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P03AtanUp = N3.frac (-53303360261) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-106606720522 : Int) * 549755813888 = (-53303360261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P03AtanRatio) = q11EdgeS003G013082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P03AtanH0 : Rat := ((8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G013082P03AtanH1 : Rat := ((2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G013082P03AtanH2 : Rat := ((1216262742628649613884459255880779951013301047762495932972783093700132950413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G013082P03AtanH3 : Rat := ((143638863003918040468568849153417540721038880803599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G013082P03AtanH4 : Rat := ((13195899080014899657226175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G013082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P03AtanP1 : Rat := ((11364992860669029393529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G013082P03AtanP2 : Rat := ((129163062723058008161622030735285781547073841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G013082P03AtanP3 : Rat := ((1467937285709700305642611791809880176777767601226710851208810574889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G013082P03AtanP4 : Rat := ((16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G013082P03AtanP5 : Rat := ((189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G013082P03AtanP6 : Rat := ((2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G013082P03AtanH6_exact : hsum (-q11EdgeS003G013082P03AtanDown ^ 2) 6 0 = q11EdgeS003G013082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge8 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (-11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P03AtanH5_exact : hsum (-q11EdgeS003G013082P03AtanDown ^ 2) 5 1 = q11EdgeS003G013082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge8 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (-11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11364992860669029393529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH6)) = q11EdgeS003G013082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P03AtanDown ^ 2) 5 0 q11EdgeS003G013082P03AtanH6 q11EdgeS003G013082P03AtanH5 q11EdgeS003G013082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_68a7690b34546fa0 : q11EdgeS003G013082P03AtanH4 = N3.frac (13195899080014899657226175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanH4_exact : hsum (-q11EdgeS003G013082P03AtanDown ^ 2) 4 2 = q11EdgeS003G013082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge8 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (-11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P03AtanH4 = N3.frac (13195899080014899657226175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_68a7690b34546fa0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11364992860669029393529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11364992860669029393529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH5) = N3.frac (-11364992860669029393529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11364992860669029393529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13195899080014899657226175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH5)) = N3.frac (13195899080014899657226175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13195899080014899657226175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13195899080014899657226175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH5)) = q11EdgeS003G013082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P03AtanDown ^ 2) 4 1 q11EdgeS003G013082P03AtanH5 q11EdgeS003G013082P03AtanH4 q11EdgeS003G013082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8be9cba5ba9e216b : q11EdgeS003G013082P03AtanH3 = N3.frac (143638863003918040468568849153417540721038880803599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanH3_exact : hsum (-q11EdgeS003G013082P03AtanDown ^ 2) 3 3 = q11EdgeS003G013082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge8 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (-11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P03AtanH3 = N3.frac (143638863003918040468568849153417540721038880803599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8be9cba5ba9e216b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P03AtanH4 = N3.frac (13195899080014899657226175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_68a7690b34546fa0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11364992860669029393529 : Int) * (13195899080014899657226175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-149971298834478347656564183642068317842634421575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH4) = N3.frac (-149971298834478347656564183642068317842634421575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-149971298834478347656564183642068317842634421575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143638863003918040468568849153417540721038880803599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH4)) = N3.frac (143638863003918040468568849153417540721038880803599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143638863003918040468568849153417540721038880803599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143638863003918040468568849153417540721038880803599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH4)) = q11EdgeS003G013082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P03AtanDown ^ 2) 3 2 q11EdgeS003G013082P03AtanH4 q11EdgeS003G013082P03AtanH3 q11EdgeS003G013082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67b1470c03dcbcc4 : q11EdgeS003G013082P03AtanH2 = N3.frac (1216262742628649613884459255880779951013301047762495932972783093700132950413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanH2_exact : hsum (-q11EdgeS003G013082P03AtanDown ^ 2) 2 4 = q11EdgeS003G013082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge8 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (-11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P03AtanH2 = N3.frac (1216262742628649613884459255880779951013301047762495932972783093700132950413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67b1470c03dcbcc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P03AtanH3 = N3.frac (143638863003918040468568849153417540721038880803599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8be9cba5ba9e216b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11364992860669029393529 : Int) * (143638863003918040468568849153417540721038880803599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1632454652554145303353182426812516091029058554461601001098000759130510871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH3) = N3.frac (-1632454652554145303353182426812516091029058554461601001098000759130510871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1632454652554145303353182426812516091029058554461601001098000759130510871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216262742628649613884459255880779951013301047762495932972783093700132950413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH3)) = N3.frac (1216262742628649613884459255880779951013301047762495932972783093700132950413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216262742628649613884459255880779951013301047762495932972783093700132950413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216262742628649613884459255880779951013301047762495932972783093700132950413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH3)) = q11EdgeS003G013082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P03AtanDown ^ 2) 2 3 q11EdgeS003G013082P03AtanH3 q11EdgeS003G013082P03AtanH2 q11EdgeS003G013082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_126a08777810599f : q11EdgeS003G013082P03AtanH1 = N3.frac (2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanH1_exact : hsum (-q11EdgeS003G013082P03AtanDown ^ 2) 1 5 = q11EdgeS003G013082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge8 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (-11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P03AtanH1 = N3.frac (2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_126a08777810599f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P03AtanH2 = N3.frac (1216262742628649613884459255880779951013301047762495932972783093700132950413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67b1470c03dcbcc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11364992860669029393529 : Int) * (1216262742628649613884459255880779951013301047762495932972783093700132950413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13822817386672336018311399974483336948337345010205216383011561350698832069735943379581478820077477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH2) = N3.frac (-13822817386672336018311399974483336948337345010205216383011561350698832069735943379581478820077477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13822817386672336018311399974483336948337345010205216383011561350698832069735943379581478820077477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH2)) = N3.frac (2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH2)) = q11EdgeS003G013082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P03AtanDown ^ 2) 1 4 q11EdgeS003G013082P03AtanH2 q11EdgeS003G013082P03AtanH1 q11EdgeS003G013082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21122bb101dce2e6 : q11EdgeS003G013082P03AtanH0 = N3.frac (8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanH0_exact : hsum (-q11EdgeS003G013082P03AtanDown ^ 2) 0 6 = q11EdgeS003G013082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge8 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (-11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P03AtanH0 = N3.frac (8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21122bb101dce2e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P03AtanH1 = N3.frac (2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_126a08777810599f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11364992860669029393529 : Int) * (2453242209101978809147938670651349355417786378311728732905821495683964951206903891896939731591667803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-27881080191935907325172866762068532019755103237178722594833081583966327868087685876470978892783220382584724132110725846787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH1) = N3.frac (-27881080191935907325172866762068532019755103237178722594833081583966327868087685876470978892783220382584724132110725846787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-27881080191935907325172866762068532019755103237178722594833081583966327868087685876470978892783220382584724132110725846787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH1)) = N3.frac (8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P03AtanDown ^ 2)) * q11EdgeS003G013082P03AtanH1)) = q11EdgeS003G013082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P03AtanDown ^ 2) 0 5 q11EdgeS003G013082P03AtanH1 q11EdgeS003G013082P03AtanH0 q11EdgeS003G013082P03AtanH1_exact hBridge33
theorem q11EdgeS003G013082P03AtanP0_exact : (q11EdgeS003G013082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c2d20c1724d50f6 : q11EdgeS003G013082P03AtanP1 = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanP1_exact : (q11EdgeS003G013082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P03AtanP1 = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c2d20c1724d50f6
  have hBridge2 : q11EdgeS003G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge10 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11364992860669029393529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P03AtanP0 * (q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11364992860669029393529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11364992860669029393529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P03AtanP0 * (q11EdgeS003G013082P03AtanDown ^ 2)) = q11EdgeS003G013082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03AtanDown ^ 2) 0 q11EdgeS003G013082P03AtanP0 q11EdgeS003G013082P03AtanP1 q11EdgeS003G013082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_87165127050fb60b : q11EdgeS003G013082P03AtanP2 = N3.frac (129163062723058008161622030735285781547073841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanP2_exact : (q11EdgeS003G013082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P03AtanP2 = N3.frac (129163062723058008161622030735285781547073841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87165127050fb60b
  have hBridge2 : q11EdgeS003G013082P03AtanP1 = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c2d20c1724d50f6
  have hBridge3 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge10 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11364992860669029393529 : Int) * (11364992860669029393529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (129163062723058008161622030735285781547073841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P03AtanP1 * (q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (129163062723058008161622030735285781547073841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129163062723058008161622030735285781547073841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (129163062723058008161622030735285781547073841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P03AtanP1 * (q11EdgeS003G013082P03AtanDown ^ 2)) = q11EdgeS003G013082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03AtanDown ^ 2) 1 q11EdgeS003G013082P03AtanP1 q11EdgeS003G013082P03AtanP2 q11EdgeS003G013082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bcd34f9de77c27f5 : q11EdgeS003G013082P03AtanP3 = N3.frac (1467937285709700305642611791809880176777767601226710851208810574889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanP3_exact : (q11EdgeS003G013082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P03AtanP3 = N3.frac (1467937285709700305642611791809880176777767601226710851208810574889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcd34f9de77c27f5
  have hBridge2 : q11EdgeS003G013082P03AtanP2 = N3.frac (129163062723058008161622030735285781547073841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87165127050fb60b
  have hBridge3 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge10 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129163062723058008161622030735285781547073841 : Int) * (11364992860669029393529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1467937285709700305642611791809880176777767601226710851208810574889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P03AtanP2 * (q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (1467937285709700305642611791809880176777767601226710851208810574889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1467937285709700305642611791809880176777767601226710851208810574889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1467937285709700305642611791809880176777767601226710851208810574889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P03AtanP2 * (q11EdgeS003G013082P03AtanDown ^ 2)) = q11EdgeS003G013082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03AtanDown ^ 2) 2 q11EdgeS003G013082P03AtanP2 q11EdgeS003G013082P03AtanP3 q11EdgeS003G013082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0c0c26d0be7d91be : q11EdgeS003G013082P03AtanP4 = N3.frac (16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanP4_exact : (q11EdgeS003G013082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P03AtanP4 = N3.frac (16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c0c26d0be7d91be
  have hBridge2 : q11EdgeS003G013082P03AtanP3 = N3.frac (1467937285709700305642611791809880176777767601226710851208810574889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcd34f9de77c27f5
  have hBridge3 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge10 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1467937285709700305642611791809880176777767601226710851208810574889 : Int) * (11364992860669029393529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P03AtanP3 * (q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P03AtanP3 * (q11EdgeS003G013082P03AtanDown ^ 2)) = q11EdgeS003G013082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03AtanDown ^ 2) 3 q11EdgeS003G013082P03AtanP3 q11EdgeS003G013082P03AtanP4 q11EdgeS003G013082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65ed1447daebfcb8 : q11EdgeS003G013082P03AtanP5 = N3.frac (189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanP5_exact : (q11EdgeS003G013082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P03AtanP5 = N3.frac (189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65ed1447daebfcb8
  have hBridge2 : q11EdgeS003G013082P03AtanP4 = N3.frac (16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0c0c26d0be7d91be
  have hBridge3 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge10 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16683096772000617198365067919507517190229014738620685232931866029925654187999429506493281 : Int) * (11364992860669029393529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P03AtanP4 * (q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P03AtanP4 * (q11EdgeS003G013082P03AtanDown ^ 2)) = q11EdgeS003G013082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03AtanDown ^ 2) 4 q11EdgeS003G013082P03AtanP4 q11EdgeS003G013082P03AtanP5 q11EdgeS003G013082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65172c56fa9caa0f : q11EdgeS003G013082P03AtanP6 = N3.frac (2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanP6_exact : (q11EdgeS003G013082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P03AtanP6 = N3.frac (2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65172c56fa9caa0f
  have hBridge2 : q11EdgeS003G013082P03AtanP5 = N3.frac (189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65ed1447daebfcb8
  have hBridge3 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-106606720523 : Int) * (-106606720523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11364992860669029393529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P03AtanDown ^ 2) = (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanDown) := pow_two q11EdgeS003G013082P03AtanDown
  have hBridge10 : (q11EdgeS003G013082P03AtanDown ^ 2) = N3.frac (11364992860669029393529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189603275707637544490569391090853856063807022283394313775776693791944418606022051411725299475500847554943378649 : Int) * (11364992860669029393529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P03AtanP5 * (q11EdgeS003G013082P03AtanDown ^ 2)) = N3.frac (2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P03AtanP5 * (q11EdgeS003G013082P03AtanDown ^ 2)) = q11EdgeS003G013082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P03AtanDown ^ 2) 5 q11EdgeS003G013082P03AtanP5 q11EdgeS003G013082P03AtanP6 q11EdgeS003G013082P03AtanP5_exact hBridge19
def q11EdgeS003G013082P03AtanSeries : QI := ⟨((-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667 : Rat) / (45045 * 2 ^ 520)), ((-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G013082P03AtanShifted : QI := ⟨((2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G013082P03AtanPositive : QI := ⟨((20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G013082P03AtanValue : QI := ⟨((782013231677 : Rat) / 549755813888), ((391006615839 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6b9124246e58c13d : q11EdgeS003G013082P03AtanSeries.lo = N3.frac (-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a24e35bf9ea0e3b : q11EdgeS003G013082P03AtanSeries.hi = N3.frac (-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanSeries_exact : atser q11EdgeS003G013082P03AtanRatio = q11EdgeS003G013082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P03AtanRatio q11EdgeS003G013082P03AtanDown q11EdgeS003G013082P03AtanUp q11EdgeS003G013082P03AtanH0 q11EdgeS003G013082P03AtanP6 q11EdgeS003G013082P03AtanSeries
    q11EdgeS003G013082P03AtanDown_exact q11EdgeS003G013082P03AtanUp_exact q11EdgeS003G013082P03AtanH0_exact q11EdgeS003G013082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P03AtanDown = N3.frac (-106606720523) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P03AtanUp = N3.frac (-53303360261) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G013082P03AtanH0 = N3.frac (8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21122bb101dce2e6
  have hBridge7 : q11EdgeS003G013082P03AtanP6 = N3.frac (2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_65172c56fa9caa0f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-106606720523 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106606720522 rfl
  have hBridge11 : q11EdgeS003G013082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-106606720523 : Int) * (8919614747379202355832587064228367612532675468916080749363401588829377682420267053515250170222894365542819766753459338701053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-950890876546683872250907808132258636717775685920194594187884563344947625321790860005124959615380276243574788063646086764347555016810719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanH0) = N3.frac (-950890876546683872250907808132258636717775685920194594187884563344947625321790860005124959615380276243574788063646086764347555016810719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082P03AtanDown) = N3.frac (106606720523) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-106606720523) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (106606720523 : Int) * (2154839874776762305161045991785978080450039283729777143871452452412829654512849080982474385463615912773520189883370697263474677362321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (229720412302142616081104870552677118852741347984951453029777093832457487998257947688776041072125875398062212677794391888374885825452549657613883 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082P03AtanDown) * q11EdgeS003G013082P03AtanP6) = N3.frac (229720412302142616081104870552677118852741347984951453029777093832457487998257947688776041072125875398062212677794391888374885825452549657613883) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (229720412302142616081104870552677118852741347984951453029777093832457487998257947688776041072125875398062212677794391888374885825452549657613883 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (229720412302142616081104870552677118852741347984951453029777093832457487998257947688776041072125875398062212677794391888374885825452549657613883 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082P03AtanDown) * q11EdgeS003G013082P03AtanP6) / (13 : Rat)) = N3.frac (229720412302142616081104870552677118852741347984951453029777093832457487998257947688776041072125875398062212677794391888374885825452549657613883) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-950890876546683872250907808132258636717775685920194594187884563344947625321790860005124959615380276243574788063646086764347555016810719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (229720412302142616081104870552677118852741347984951453029777093832457487998257947688776041072125875398062212677794391888374885825452549657613883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanH0) - (((-q11EdgeS003G013082P03AtanDown) * q11EdgeS003G013082P03AtanP6) / (13 : Rat))) = N3.frac (-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-950890876546683872250907808132258636717775685920194594187884563344947625321790860005124959615380276243574788063646086764347555016810719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (229720412302142616081104870552677118852741347984951453029777093832457487998257947688776041072125875398062212677794391888374885825452549657613883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14944234919811752585644402070752556418334510584680468898626644705894950619651767807106598455900237658574541292503280416581377308308773646701738755398712987802477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanH0) + (((-q11EdgeS003G013082P03AtanDown) * q11EdgeS003G013082P03AtanP6) / (13 : Rat))) = N3.frac (-14944234919811752585644402070752556418334510584680468898626644705894950619651767807106598455900237658574541292503280416581377308308773646701738755398712987802477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-53303360261 : Int) * 1099511627776 - (-106606720523 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G013082P03AtanUp - q11EdgeS003G013082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14944234919811752585644402070752556418334510584680468898626644705894950619651767807106598455900237658574541292503280416581377308308773646701738755398712987802477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanH0) + (((-q11EdgeS003G013082P03AtanDown) * q11EdgeS003G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P03AtanUp - q11EdgeS003G013082P03AtanDown)) = N3.frac (-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082P03AtanSeries.lo = N3.frac (-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b9124246e58c13d
  have hBridge53 : q11EdgeS003G013082P03AtanSeries.hi = N3.frac (-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a24e35bf9ea0e3b
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanH0) - (((-q11EdgeS003G013082P03AtanDown) * q11EdgeS003G013082P03AtanP6) / (13 : Rat))) = q11EdgeS003G013082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082P03AtanDown * q11EdgeS003G013082P03AtanH0) + (((-q11EdgeS003G013082P03AtanDown) * q11EdgeS003G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P03AtanUp - q11EdgeS003G013082P03AtanDown)) = q11EdgeS003G013082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2a6cd105a3bd0e3c : q11EdgeS003G013082P03AtanShifted.lo = N3.frac (2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_789bdb98bfd9949c : q11EdgeS003G013082P03AtanShifted.hi = N3.frac (2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanShifted_exact : atanS q11EdgeS003G013082P03AtanReduced = q11EdgeS003G013082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P03AtanReduced q11EdgeS003G013082P03AtanRatio q11EdgeS003G013082P03AtanIndex q11EdgeS003G013082P03AtanSeries q11EdgeS003G013082P03AtanShifted
    q11EdgeS003G013082P03AtanIndex_exact q11EdgeS003G013082P03AtanRatio_exact q11EdgeS003G013082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082P03AtanSeries.lo = N3.frac (-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b9124246e58c13d
  have hBridge9 : q11EdgeS003G013082P03AtanSeries.hi = N3.frac (-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a24e35bf9ea0e3b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14944234919813344548101655919081998475087440637114118396168180419464446974912026737498426383477720876539171124819788987715234423444560084660509141567840252011667 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G013082P03AtanSeries.lo) = N3.frac (2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14944234919671133422195418200689972371118477408438023295290301080404499894405442937131462113541918470162046296662386012469013546980448192637265214587091146824557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G013082P03AtanSeries.hi) = N3.frac (2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082P03AtanShifted.lo = N3.frac (2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a6cd105a3bd0e3c
  have hBridge21 : q11EdgeS003G013082P03AtanShifted.hi = N3.frac (2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_789bdb98bfd9949c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G013082P03AtanSeries.lo) = q11EdgeS003G013082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G013082P03AtanSeries.hi) = q11EdgeS003G013082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_203ab11cda4032ab : q11EdgeS003G013082P03AtanPositive.lo = N3.frac (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_728694094855d1eb : q11EdgeS003G013082P03AtanPositive.hi = N3.frac (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P03AtanPositive_exact : atanP q11EdgeS003G013082P03AtanMagnitude = q11EdgeS003G013082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P03AtanMagnitude q11EdgeS003G013082P03AtanReduced q11EdgeS003G013082P03AtanShifted q11EdgeS003G013082P03AtanPositive
    q11EdgeS003G013082P03AtanReduced_exact q11EdgeS003G013082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P03AtanMagnitude = N3.frac (553452529695363435591) (82696810618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82696810618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82696810618749999999 rfl
  have hInt7 : (1 : Int) * 82696810618750000000 < (553452529695363435591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470755719076613435590 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P03AtanShifted.lo = N3.frac (2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a6cd105a3bd0e3c
  have hBridge24 : q11EdgeS003G013082P03AtanShifted.hi = N3.frac (2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_789bdb98bfd9949c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2187014144289322120459880063133823571297737719087799751007546996626762566130882451811389184802449554861406571514080812921447963261481763358416389318261535344663633232928629283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P03AtanShifted.hi) = N3.frac (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2187014144275759810601990646535254710425438243401658120992194647139944035793285805799466628627985345949035362639283163950350666660115610855066504624143384499360346002973597149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P03AtanShifted.lo) = N3.frac (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P03AtanPositive.lo = N3.frac (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_203ab11cda4032ab
  have hBridge46 : q11EdgeS003G013082P03AtanPositive.hi = N3.frac (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_728694094855d1eb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P03AtanShifted.hi) = q11EdgeS003G013082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P03AtanShifted.lo) = q11EdgeS003G013082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P03AtanValue_exact : atanI q11EdgeS003G013082P03AtanArgument = q11EdgeS003G013082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P03AtanArgument q11EdgeS003G013082P03AtanMagnitude q11EdgeS003G013082P03AtanPositive q11EdgeS003G013082P03AtanValue
    q11EdgeS003G013082P03AtanMagnitude_exact q11EdgeS003G013082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P03AtanArgument = N3.frac (553452529695363435591) (82696810618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82696810618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82696810618749999999 rfl
  have hInt7 : (0 : Int) * 82696810618750000000 ≤ (553452529695363435591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553452529695363435591 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P03AtanPositive.lo = N3.frac (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_203ab11cda4032ab
  have hBridge10 : q11EdgeS003G013082P03AtanPositive.hi = N3.frac (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_728694094855d1eb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1564026463354 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9062933764480176105470341064460212564864542653343586893721588925445677547689824333260264789443050274941072346971086205284638551929365362986656119143613660872957197164899991552 rfl
  have hInt13 : (20974358834171174809513088564731574885631695094844126806880235330045854588053819200797216762897437796625270254483772281488781252198250332048687382660353408798821286499217382877 : Int) * 1099511627776 < ((1564026463354 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5682054228787994948004071924899707816295321443057398450505897042143357138215032199211425341438985000945096721681508134576380580181575390022062233382730531127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P03AtanPositive.lo) = N3.frac (1564026463354) 1099511627776 := root129_rdn_cert (1564026463354 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1564026463356 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9229863240523917482170681870308646795011617793114805881495917400076983837392085771963384891862884495160469145274806996259569832496880160657589947200352602013317128443444330495 rfl
  have hInt17 : (20974358834184737119444702921296484601771366635477068038801387000014678045112553276647084492501426288199999914012980106839309394142879456251342363015026263409168165491804135971 : Int) * 1099511627776 ≤ (1564026463356 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5515124752744253571303731119051273586148246303286179462731568567512050848512770760508305239019150780725699923377787343601449299614060592351128405325991589986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G013082P03AtanPositive.hi) = N3.frac (1564026463356) 1099511627776 := root129_rup_cert (1564026463356 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P03AtanValue.lo = N3.frac (782013231677) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G013082P03AtanValue.hi = N3.frac (391006615839) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1564026463354 : Int) * 549755813888 = (782013231677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P03AtanPositive.lo) = q11EdgeS003G013082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1564026463356 : Int) * 274877906944 = (391006615839 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P03AtanPositive.hi) = q11EdgeS003G013082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P03 : EV := ⟨⟨((-52390210819 : Rat) / 137438953472), ((-419121686543 : Rat) / 1099511627776)⟩, ⟨((1252005974583 : Rat) / 2199023255552), ((19562593353 : Rat) / 34359738368)⟩, ⟨((782013231677 : Rat) / 549755813888), ((391006615839 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G013082P03AtU_exact : edge q11EdgeS003G013082P03U q11EdgeS003G013082Y = q11EdgeS003G013082P03 := by
  refine q11Edge082_exact q11EdgeS003G013082P03U q11EdgeS003G013082Y q11EdgeS003G013082P03LogArgument q11EdgeS003G013082P03AtanArgument q11EdgeS003G013082P03LogValue q11EdgeS003G013082P03AtanValue q11EdgeS003G013082P03
    q11EdgeS003G013082P03LogArgument_exact q11EdgeS003G013082P03AtanArgument_exact q11EdgeS003G013082P03LogValue_exact q11EdgeS003G013082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P03U = N3.frac (553452529695363435591) (316673078308354701250) := rfl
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
  have hInt17 : 0 < (316673078308354701250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316673078308354701249 rfl
  have hInt18 : (0 : Int) * 316673078308354701250 ≤ (553452529695363435591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553452529695363435591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P03LogValue.lo = N3.frac (1252005974583) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G013082P03LogValue.hi = N3.frac (19562593353) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1252005974583 : Int) * (2199023255552 : Int) = (1252005974583 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.lo) = N3.frac (1252005974583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (19562593353 : Int) * (34359738368 : Int) = (19562593353 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.hi) = N3.frac (19562593353) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P03AtanValue.lo = N3.frac (782013231677) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G013082P03AtanValue.hi = N3.frac (391006615839) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1252005974583 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-947017280969 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.lo) - (1 : Rat)) = N3.frac (-947017280969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316673078308354701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (553452529695363435591 : Int) * (-947017280969 : Int) * (696371463607311588063539363840000 : Int) = (-524129109817517810659651181567679 : Int) * 316673078308354701250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.lo) - (1 : Rat))) = N3.frac (-524129109817517810659651181567679) (696371463607311588063539363840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (782013231677 : Int) * (2176160823772848712698560512 : Int) = (808375001516869218376796875 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P03AtanValue.lo) = N3.frac (808375001516869218376796875) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (696371463607311588063539363840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-524129109817517810659651181567679 : Int) * 2176160823772848712698560512 + (808375001516869218376796875 : Int) * 696371463607311588063539363840000) * (696371463607311588063539363840000 : Int) = (-265449109332119660779076181567679 : Int) * 696371463607311588063539363840000 * 2176160823772848712698560512 := rfl
  have hBridge57 : ((q11EdgeS003G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P03AtanValue.lo)) = N3.frac (-265449109332119660779076181567679) (696371463607311588063539363840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((19562593353 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-14797145015 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.hi) - (1 : Rat)) = N3.frac (-14797145015) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316673078308354701250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2176160823772848712698560512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (553452529695363435591 : Int) * (-14797145015 : Int) * (2176160823772848712698560512000 : Int) = (-1637903468164177305913727845773 : Int) * 316673078308354701250 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS003G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1637903468164177305913727845773) (2176160823772848712698560512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1088080411886424356349280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (391006615839 : Int) * (1088080411886424356349280256 : Int) = (404187500758951464254765625 : Int) * 253338462646683761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P03AtanValue.hi) = N3.frac (404187500758951464254765625) (1088080411886424356349280256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2176160823772848712698560512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1088080411886424356349280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2176160823772848712698560512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1637903468164177305913727845773 : Int) * 1088080411886424356349280256 + (404187500758951464254765625 : Int) * 2176160823772848712698560512000) * (2176160823772848712698560512000 : Int) = (-829528466646274377404196595773 : Int) * 2176160823772848712698560512000 * 1088080411886424356349280256 := rfl
  have hBridge77 : ((q11EdgeS003G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P03AtanValue.hi)) = N3.frac (-829528466646274377404196595773) (2176160823772848712698560512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (696371463607311588063539363840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-419121686552 : Int) * 696371463607311588063539363840000 ≤ (-265449109332119660779076181567679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332842204149093194072698279428096 rfl
  have hInt80 : (-265449109332119660779076181567679 : Int) * 1099511627776 < ((-419121686552 : Int)+1) * 696371463607311588063539363840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363529259458218393990841084411903 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P03AtanValue.lo))) = N3.frac (-419121686552) 1099511627776 := root129_rdn_cert (-419121686552 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2176160823772848712698560512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-419121686543 : Int)-1) * 2176160823772848712698560512000 < (-829528466646274377404196595773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882257315970838758591039537151 rfl
  have hInt84 : (-829528466646274377404196595773 : Int) * 1099511627776 ≤ (-419121686543 : Int) * 2176160823772848712698560512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293903507802009954107520974848 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P03AtanValue.hi))) = N3.frac (-419121686543) 1099511627776 := root129_rup_cert (-419121686543 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P03.g.lo = N3.frac (-52390210819) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-419121686552 : Int) * 137438953472 = (-52390210819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P03AtanValue.lo))) = q11EdgeS003G013082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P03.g.hi = N3.frac (-419121686543) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-419121686543 : Int) * 1099511627776 = (-419121686543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P03AtanValue.hi))) = q11EdgeS003G013082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P03.l.lo = N3.frac (1252005974583) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1252005974583 : Int) * 2199023255552 = (1252005974583 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.lo) = q11EdgeS003G013082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P03.l.hi = N3.frac (19562593353) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (19562593353 : Int) * 34359738368 = (19562593353 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P03LogValue.hi) = q11EdgeS003G013082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P03.a.lo = N3.frac (782013231677) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (782013231677 : Int) * 549755813888 = (782013231677 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G013082P03AtanValue.lo = q11EdgeS003G013082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P03.a.hi = N3.frac (391006615839) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (391006615839 : Int) * 274877906944 = (391006615839 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G013082P03AtanValue.hi = q11EdgeS003G013082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P03_exact : edge (q11EdgeS003G013082X - pinnedEdge 3) q11EdgeS003G013082Y = q11EdgeS003G013082P03 := by
  rw [q11EdgeS003G013082P03U_exact]
  exact q11EdgeS003G013082P03AtU_exact

end Li2Lean.P0.Q11Data
end
