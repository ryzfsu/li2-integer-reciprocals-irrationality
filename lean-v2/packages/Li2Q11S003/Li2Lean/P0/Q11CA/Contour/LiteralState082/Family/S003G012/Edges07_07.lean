/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082P07U : Rat := ((790796749638724016387 : Rat) / 632903270358591580625)
def q11EdgeS003G012082P07LogArgument : Rat := ((651262961793852070214319583335540644533769 : Rat) / 400566549630600468072650209195135875390625)
def q11EdgeS003G012082P07AtanArgument : Rat := ((3453260915452943303 : Rat) / 702818893750000000)
theorem q11EdgeS003G012082P07U_exact : q11EdgeS003G012082X - pinnedEdge 7 = q11EdgeS003G012082P07U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (632903270358591580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (36 : Int) * 5063226162868732645000) * (632903270358591580625 : Int) = (790796749638724016387 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 7) = N3.frac (790796749638724016387) (632903270358591580625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P07U = N3.frac (790796749638724016387) (632903270358591580625) := rfl
  have hInt9 : (632903270358591580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (632903270358591580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (790796749638724016387 : Int) * 632903270358591580625 = (790796749638724016387 : Int) * 632903270358591580625 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 7) = q11EdgeS003G012082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P07LogArgument_exact : q11EdgeS003G012082P07U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P07LogArgument := by
  have hBridge1 : q11EdgeS003G012082P07U = N3.frac (790796749638724016387) (632903270358591580625) := rfl
  have hInt2 : (632903270358591580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (632903270358591580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (790796749638724016387 : Int) * (790796749638724016387 : Int) * (400566549630600468072650209195135875390625 : Int) = (625359499239170752742093020835540644533769 : Int) * 632903270358591580625 * 632903270358591580625 := rfl
  have hBridge6 : (q11EdgeS003G012082P07U * q11EdgeS003G012082P07U) = N3.frac (625359499239170752742093020835540644533769) (400566549630600468072650209195135875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07U ^ 2) = (q11EdgeS003G012082P07U * q11EdgeS003G012082P07U) := pow_two q11EdgeS003G012082P07U
  have hBridge8 : (q11EdgeS003G012082P07U ^ 2) = N3.frac (625359499239170752742093020835540644533769) (400566549630600468072650209195135875390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((625359499239170752742093020835540644533769 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 400566549630600468072650209195135875390625) * (400566549630600468072650209195135875390625 : Int) = (651262961793852070214319583335540644533769 : Int) * 400566549630600468072650209195135875390625 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P07U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (651262961793852070214319583335540644533769) (400566549630600468072650209195135875390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P07LogArgument = N3.frac (651262961793852070214319583335540644533769) (400566549630600468072650209195135875390625) := rfl
  have hInt23 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (651262961793852070214319583335540644533769 : Int) * 400566549630600468072650209195135875390625 = (651262961793852070214319583335540644533769 : Int) * 400566549630600468072650209195135875390625 := rfl
  have hBridge26 : ((q11EdgeS003G012082P07U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P07AtanArgument_exact : q11EdgeS003G012082P07U / q11EdgeS003G012082Y = q11EdgeS003G012082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P07U = N3.frac (790796749638724016387) (632903270358591580625) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (632903270358591580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (702818893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (790796749638724016387 : Int) * 1012645232573746529 * (702818893750000000 : Int) = (3453260915452943303 : Int) * 632903270358591580625 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P07U / q11EdgeS003G012082Y) = N3.frac (3453260915452943303) (702818893750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P07AtanArgument = N3.frac (3453260915452943303) (702818893750000000) := rfl
  have hInt10 : (702818893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (702818893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3453260915452943303 : Int) * 702818893750000000 = (3453260915452943303 : Int) * 702818893750000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P07U / q11EdgeS003G012082Y) = q11EdgeS003G012082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P07LogK : Int := 1
def q11EdgeS003G012082P07LogDown : Rat := ((446911505649 : Rat) / 549755813888)
def q11EdgeS003G012082P07LogUp : Rat := ((893823011299 : Rat) / 1099511627776)
def q11EdgeS003G012082P07LogY : Rat := ((-102844308239 : Rat) / 996667319537)
theorem q11EdgeS003G012082P07LogK_exact : logRed q11EdgeS003G012082P07LogArgument = q11EdgeS003G012082P07LogK := by
  have hBridge1 : q11EdgeS003G012082P07LogArgument = N3.frac (651262961793852070214319583335540644533769) (400566549630600468072650209195135875390625) := rfl
  have hInt2 : (400566549630600468072650209195135875390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12315295080734971812450303362937743747829 : Int) * 651262961793852070214319583335540644533769 + (-20022878987377144745972147370004560957212 : Int) * 400566549630600468072650209195135875390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P07LogArgument.num = (651262961793852070214319583335540644533769 : Int) ∧ q11EdgeS003G012082P07LogArgument.den = (400566549630600468072650209195135875390625 : Nat) := N3.canonical hInt2 (12315295080734971812450303362937743747829) (-20022878987377144745972147370004560957212) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 651262961793852070214319583335540644533769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (651262961793852070214319583335540644533769 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 651262961793852070214319583335540644533769 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 400566549630600468072650209195135875390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (400566549630600468072650209195135875390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 400566549630600468072650209195135875390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (651262961793852070214319583335540644533769 : Int) * 1 * (400566549630600468072650209195135875390625 : Int) = (651262961793852070214319583335540644533769 : Int) * 400566549630600468072650209195135875390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P07LogArgument / pow2z (0 : Int)) = N3.frac (651262961793852070214319583335540644533769) (400566549630600468072650209195135875390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400566549630600468072650209195135875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400566549630600468072650209195135875390624 rfl
  have hInt41 : (4 : Int) * 400566549630600468072650209195135875390625 < (651262961793852070214319583335540644533769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351522686859154338352357913226078432038806 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G012082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 651262961793852070214319583335540644533769 : Int) - (Nat.log2 400566549630600468072650209195135875390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G012082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G012082P07LogDown_exact : rdn (q11EdgeS003G012082P07LogArgument / pow2z q11EdgeS003G012082P07LogK) = q11EdgeS003G012082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogArgument = N3.frac (651262961793852070214319583335540644533769) (400566549630600468072650209195135875390625) := rfl
  have hInt10 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801133099261200936145300418390271750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (651262961793852070214319583335540644533769 : Int) * 1 * (801133099261200936145300418390271750781250 : Int) = (651262961793852070214319583335540644533769 : Int) * 400566549630600468072650209195135875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P07LogArgument / pow2z q11EdgeS003G012082P07LogK) = N3.frac (651262961793852070214319583335540644533769) (801133099261200936145300418390271750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801133099261200936145300418390271750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (893823011298 : Int) * 801133099261200936145300418390271750781250 ≤ (651262961793852070214319583335540644533769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31026869444937821082383592493090713805244 rfl
  have hInt18 : (651262961793852070214319583335540644533769 : Int) * 1099511627776 < ((893823011298 : Int)+1) * 801133099261200936145300418390271750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770106229816263115062916825897181036976005 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P07LogArgument / pow2z q11EdgeS003G012082P07LogK)) = N3.frac (893823011298) 1099511627776 := root129_rdn_cert (893823011298 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P07LogDown = N3.frac (446911505649) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (893823011298 : Int) * 549755813888 = (446911505649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P07LogArgument / pow2z q11EdgeS003G012082P07LogK)) = q11EdgeS003G012082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P07LogUp_exact : rup (q11EdgeS003G012082P07LogArgument / pow2z q11EdgeS003G012082P07LogK) = q11EdgeS003G012082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogArgument = N3.frac (651262961793852070214319583335540644533769) (400566549630600468072650209195135875390625) := rfl
  have hInt10 : (400566549630600468072650209195135875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (801133099261200936145300418390271750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (651262961793852070214319583335540644533769 : Int) * 1 * (801133099261200936145300418390271750781250 : Int) = (651262961793852070214319583335540644533769 : Int) * 400566549630600468072650209195135875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P07LogArgument / pow2z q11EdgeS003G012082P07LogK) = N3.frac (651262961793852070214319583335540644533769) (801133099261200936145300418390271750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (801133099261200936145300418390271750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((893823011299 : Int)-1) * 801133099261200936145300418390271750781250 < (651262961793852070214319583335540644533769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31026869444937821082383592493090713805243 rfl
  have hInt18 : (651262961793852070214319583335540644533769 : Int) * 1099511627776 ≤ (893823011299 : Int) * 801133099261200936145300418390271750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 770106229816263115062916825897181036976006 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P07LogArgument / pow2z q11EdgeS003G012082P07LogK)) = N3.frac (893823011299) 1099511627776 := root129_rup_cert (893823011299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P07LogUp = N3.frac (893823011299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (893823011299 : Int) * 1099511627776 = (893823011299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P07LogArgument / pow2z q11EdgeS003G012082P07LogK)) = q11EdgeS003G012082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P07LogY_exact : logCoordinate q11EdgeS003G012082P07LogDown = q11EdgeS003G012082P07LogY := by
  have hBridge1 : q11EdgeS003G012082P07LogDown = N3.frac (446911505649) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((446911505649 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-102844308239 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P07LogDown - (1 : Rat)) = N3.frac (-102844308239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((446911505649 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (996667319537 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P07LogDown + (1 : Rat)) = N3.frac (996667319537) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102844308239 : Int) * 549755813888 * (996667319537 : Int) = (-102844308239 : Int) * 549755813888 * (996667319537 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P07LogDown - (1 : Rat)) / (q11EdgeS003G012082P07LogDown + (1 : Rat))) = N3.frac (-102844308239) (996667319537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P07LogDown = ((q11EdgeS003G012082P07LogDown - (1 : Rat)) / (q11EdgeS003G012082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P07LogDown = N3.frac (-102844308239) (996667319537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt23 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102844308239 : Int) * 996667319537 = (-102844308239 : Int) * 996667319537 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P07LogDown = q11EdgeS003G012082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P07LogH0 : Rat := ((3363210161335249873471038792773844558398413433978212100863671485406651966896153311924958936873718272359039300051735323658732 : Rat) / 3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785)
def q11EdgeS003G012082P07LogH1 : Rat := ((1131802414905157842628578448635679011040120308373440149181223607945108741417019894524936053023467107 : Rat) / 3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265)
def q11EdgeS003G012082P07LogH2 : Rat := ((684466959482850431113623009853707973290762639379568483950508647685529346912 : Rat) / 3396288288221080354481879935787384298536142365921761037353550981826442342185)
def q11EdgeS003G012082P07LogH3 : Rat := ((98502895126831088947190840346204786929020973845295 : Rat) / 683807889139905949322166116762041796072334938355573)
def q11EdgeS003G012082P07LogH4 : Rat := ((11021995769798179070368148 : Rat) / 98341228837473777727542531)
def q11EdgeS003G012082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P07LogP1 : Rat := ((10576951737158443281121 : Rat) / 993345745833068461894369)
def q11EdgeS003G012082P07LogP2 : Rat := ((111871908050179011043962584787686388235016641 : Rat) / 986735770764655049526935233422859734592113908161)
def q11EdgeS003G012082P07LogP3 : Rat := ((1183263772190570526199119420554341647764936817759161305666076134561 : Rat) / 980169780150383940687411236879475988033518720323740559120793934149045409)
def q11EdgeS003G012082P07LogP4 : Rat := ((12515323810787707416600265630970621368192332821646911865171009853446050193598237546922881 : Rat) / 973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921)
def q11EdgeS003G012082P07LogP5 : Rat := ((132373975921611470267130943938815607225722363793532963089863419282305116793917078443495947224171536462790229601 : Rat) / 967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849)
def q11EdgeS003G012082P07LogP6 : Rat := ((1400113154578658383361106862742978519685429759085201830708923154943363744964249675557975057227747298456131545203026141241723378662721 : Rat) / 960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281)
theorem q11EdgeS003G012082P07LogH6_exact : hsum (q11EdgeS003G012082P07LogY ^ 2) 6 0 = q11EdgeS003G012082P07LogH6 := by
  have hBridge1 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt2 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge6 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge8 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P07LogH5_exact : hsum (q11EdgeS003G012082P07LogY ^ 2) 5 1 = q11EdgeS003G012082P07LogH5 := by
  have hBridge1 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt2 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge6 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge8 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10576951737158443281121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 993345745833068461894369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH6)) = q11EdgeS003G012082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 5 0 q11EdgeS003G012082P07LogH6 q11EdgeS003G012082P07LogH5 q11EdgeS003G012082P07LogH6_exact hBridge32
theorem q11EdgeS003G012082P07LogH4_exact : hsum (q11EdgeS003G012082P07LogY ^ 2) 4 2 = q11EdgeS003G012082P07LogH4 := by
  have hBridge1 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt2 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge6 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge8 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogH4 = N3.frac (11021995769798179070368148) (98341228837473777727542531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10926803204163753080838059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10576951737158443281121 : Int) * (1 : Int) * (10926803204163753080838059 : Int) = (10576951737158443281121 : Int) * 993345745833068461894369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH5) = N3.frac (10576951737158443281121) (10926803204163753080838059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10926803204163753080838059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98341228837473777727542531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10926803204163753080838059 + (10576951737158443281121 : Int) * 9) * (98341228837473777727542531 : Int) = (11021995769798179070368148 : Int) * 9 * 10926803204163753080838059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH5)) = N3.frac (11021995769798179070368148) (98341228837473777727542531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98341228837473777727542531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98341228837473777727542531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11021995769798179070368148 : Int) * 98341228837473777727542531 = (11021995769798179070368148 : Int) * 98341228837473777727542531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH5)) = q11EdgeS003G012082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 4 1 q11EdgeS003G012082P07LogH5 q11EdgeS003G012082P07LogH4 q11EdgeS003G012082P07LogH5_exact hBridge32
theorem q11EdgeS003G012082P07LogH3_exact : hsum (q11EdgeS003G012082P07LogY ^ 2) 3 3 = q11EdgeS003G012082P07LogH3 := by
  have hBridge1 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt2 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge6 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge8 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogH3 = N3.frac (98502895126831088947190840346204786929020973845295) (683807889139905949322166116762041796072334938355573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P07LogH4 = N3.frac (11021995769798179070368148) (98341228837473777727542531) := rfl
  have hInt19 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98341228837473777727542531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97686841305700849903166588108863113724619276907939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10576951737158443281121 : Int) * (11021995769798179070368148 : Int) * (97686841305700849903166588108863113724619276907939 : Int) = (116579117304319863432036033905953314914528133908 : Int) * 993345745833068461894369 * 98341228837473777727542531 := rfl
  have hBridge23 : ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH4) = N3.frac (116579117304319863432036033905953314914528133908) (97686841305700849903166588108863113724619276907939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97686841305700849903166588108863113724619276907939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (683807889139905949322166116762041796072334938355573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97686841305700849903166588108863113724619276907939 + (116579117304319863432036033905953314914528133908 : Int) * 7) * (683807889139905949322166116762041796072334938355573 : Int) = (98502895126831088947190840346204786929020973845295 : Int) * 7 * 97686841305700849903166588108863113724619276907939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH4)) = N3.frac (98502895126831088947190840346204786929020973845295) (683807889139905949322166116762041796072334938355573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (683807889139905949322166116762041796072334938355573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (683807889139905949322166116762041796072334938355573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98502895126831088947190840346204786929020973845295 : Int) * 683807889139905949322166116762041796072334938355573 = (98502895126831088947190840346204786929020973845295 : Int) * 683807889139905949322166116762041796072334938355573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH4)) = q11EdgeS003G012082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 3 2 q11EdgeS003G012082P07LogH4 q11EdgeS003G012082P07LogH3 q11EdgeS003G012082P07LogH4_exact hBridge32
theorem q11EdgeS003G012082P07LogH2_exact : hsum (q11EdgeS003G012082P07LogY ^ 2) 2 4 = q11EdgeS003G012082P07LogH2 := by
  have hBridge1 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt2 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge6 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge8 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogH2 = N3.frac (684466959482850431113623009853707973290762639379568483950508647685529346912) (3396288288221080354481879935787384298536142365921761037353550981826442342185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P07LogH3 = N3.frac (98502895126831088947190840346204786929020973845295) (683807889139905949322166116762041796072334938355573) := rfl
  have hInt19 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (683807889139905949322166116762041796072334938355573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (679257657644216070896375987157476859707228473184352207470710196365288468437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10576951737158443281121 : Int) * (98502895126831088947190840346204786929020973845295 : Int) * (679257657644216070896375987157476859707228473184352207470710196365288468437 : Int) = (1041860367726872043449404539246222716706833239043255295959690264048175695 : Int) * 993345745833068461894369 * 683807889139905949322166116762041796072334938355573 := rfl
  have hBridge23 : ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH3) = N3.frac (1041860367726872043449404539246222716706833239043255295959690264048175695) (679257657644216070896375987157476859707228473184352207470710196365288468437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (679257657644216070896375987157476859707228473184352207470710196365288468437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3396288288221080354481879935787384298536142365921761037353550981826442342185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 679257657644216070896375987157476859707228473184352207470710196365288468437 + (1041860367726872043449404539246222716706833239043255295959690264048175695 : Int) * 5) * (3396288288221080354481879935787384298536142365921761037353550981826442342185 : Int) = (684466959482850431113623009853707973290762639379568483950508647685529346912 : Int) * 5 * 679257657644216070896375987157476859707228473184352207470710196365288468437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH3)) = N3.frac (684466959482850431113623009853707973290762639379568483950508647685529346912) (3396288288221080354481879935787384298536142365921761037353550981826442342185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3396288288221080354481879935787384298536142365921761037353550981826442342185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3396288288221080354481879935787384298536142365921761037353550981826442342185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (684466959482850431113623009853707973290762639379568483950508647685529346912 : Int) * 3396288288221080354481879935787384298536142365921761037353550981826442342185 = (684466959482850431113623009853707973290762639379568483950508647685529346912 : Int) * 3396288288221080354481879935787384298536142365921761037353550981826442342185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH3)) = q11EdgeS003G012082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 2 3 q11EdgeS003G012082P07LogH3 q11EdgeS003G012082P07LogH2 q11EdgeS003G012082P07LogH3_exact hBridge32
theorem q11EdgeS003G012082P07LogH1_exact : hsum (q11EdgeS003G012082P07LogY ^ 2) 1 5 = q11EdgeS003G012082P07LogH1 := by
  have hBridge1 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt2 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge6 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge8 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogH1 = N3.frac (1131802414905157842628578448635679011040120308373440149181223607945108741417019894524936053023467107) (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P07LogH2 = N3.frac (684466959482850431113623009853707973290762639379568483950508647685529346912) (3396288288221080354481879935787384298536142365921761037353550981826442342185) := rfl
  have hInt19 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3396288288221080354481879935787384298536142365921761037353550981826442342185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10576951737158443281121 : Int) * (684466959482850431113623009853707973290762639379568483950508647685529346912 : Int) * (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 : Int) = (7239573996129692679957811126070676479631546710136778942974489977497222873901533858460473549248352 : Int) * 993345745833068461894369 * 3396288288221080354481879935787384298536142365921761037353550981826442342185 := rfl
  have hBridge23 : ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH2) = N3.frac (7239573996129692679957811126070676479631546710136778942974489977497222873901533858460473549248352) (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 + (7239573996129692679957811126070676479631546710136778942974489977497222873901533858460473549248352 : Int) * 3) * (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 : Int) = (1131802414905157842628578448635679011040120308373440149181223607945108741417019894524936053023467107 : Int) * 3 * 3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH2)) = N3.frac (1131802414905157842628578448635679011040120308373440149181223607945108741417019894524936053023467107) (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1131802414905157842628578448635679011040120308373440149181223607945108741417019894524936053023467107 : Int) * 3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 = (1131802414905157842628578448635679011040120308373440149181223607945108741417019894524936053023467107 : Int) * 3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH2)) = q11EdgeS003G012082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 1 4 q11EdgeS003G012082P07LogH2 q11EdgeS003G012082P07LogH1 q11EdgeS003G012082P07LogH2_exact hBridge32
theorem q11EdgeS003G012082P07LogH0_exact : hsum (q11EdgeS003G012082P07LogY ^ 2) 0 6 = q11EdgeS003G012082P07LogH0 := by
  have hBridge1 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt2 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge6 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge8 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P07LogH0 = N3.frac (3363210161335249873471038792773844558398413433978212100863671485406651966896153311924958936873718272359039300051735323658732) (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P07LogH1 = N3.frac (1131802414905157842628578448635679011040120308373440149181223607945108741417019894524936053023467107) (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265) := rfl
  have hInt19 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10576951737158443281121 : Int) * (1131802414905157842628578448635679011040120308373440149181223607945108741417019894524936053023467107 : Int) * (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 : Int) = (11971019518451230422047760072750388128721027620796382475177156355647013693273041168212330554882748730939760219844497586947 : Int) * 993345745833068461894369 * 3373688522727084449845861912528825003681466284989910110714747353902834555629355081999426738422656265 := rfl
  have hBridge23 : ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH1) = N3.frac (11971019518451230422047760072750388128721027620796382475177156355647013693273041168212330554882748730939760219844497586947) (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 + (11971019518451230422047760072750388128721027620796382475177156355647013693273041168212330554882748730939760219844497586947 : Int) * 1) * (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 : Int) = (3363210161335249873471038792773844558398413433978212100863671485406651966896153311924958936873718272359039300051735323658732 : Int) * 1 * 3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH1)) = N3.frac (3363210161335249873471038792773844558398413433978212100863671485406651966896153311924958936873718272359039300051735323658732) (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3363210161335249873471038792773844558398413433978212100863671485406651966896153311924958936873718272359039300051735323658732 : Int) * 3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 = (3363210161335249873471038792773844558398413433978212100863671485406651966896153311924958936873718272359039300051735323658732 : Int) * 3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P07LogY ^ 2) * q11EdgeS003G012082P07LogH1)) = q11EdgeS003G012082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 0 5 q11EdgeS003G012082P07LogH1 q11EdgeS003G012082P07LogH0 q11EdgeS003G012082P07LogH1_exact hBridge32
theorem q11EdgeS003G012082P07LogP0_exact : (q11EdgeS003G012082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P07LogP0 := by
  have hBridge1 : q11EdgeS003G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P07LogP1_exact : (q11EdgeS003G012082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P07LogP1 := by
  have hBridge1 : q11EdgeS003G012082P07LogP1 = N3.frac (10576951737158443281121) (993345745833068461894369) := rfl
  have hBridge2 : q11EdgeS003G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt4 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge8 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge10 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10576951737158443281121 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 1 * 993345745833068461894369 := rfl
  have hBridge15 : (q11EdgeS003G012082P07LogP0 * (q11EdgeS003G012082P07LogY ^ 2)) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10576951737158443281121 : Int) * 993345745833068461894369 = (10576951737158443281121 : Int) * 993345745833068461894369 := rfl
  have hBridge19 : (q11EdgeS003G012082P07LogP0 * (q11EdgeS003G012082P07LogY ^ 2)) = q11EdgeS003G012082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 0 q11EdgeS003G012082P07LogP0 q11EdgeS003G012082P07LogP1 q11EdgeS003G012082P07LogP0_exact hBridge19
theorem q11EdgeS003G012082P07LogP2_exact : (q11EdgeS003G012082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P07LogP2 := by
  have hBridge1 : q11EdgeS003G012082P07LogP2 = N3.frac (111871908050179011043962584787686388235016641) (986735770764655049526935233422859734592113908161) := rfl
  have hBridge2 : q11EdgeS003G012082P07LogP1 = N3.frac (10576951737158443281121) (993345745833068461894369) := rfl
  have hBridge3 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt4 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge8 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge10 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge9.trans hBridge8
  have hInt11 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (986735770764655049526935233422859734592113908161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10576951737158443281121 : Int) * (10576951737158443281121 : Int) * (986735770764655049526935233422859734592113908161 : Int) = (111871908050179011043962584787686388235016641 : Int) * 993345745833068461894369 * 993345745833068461894369 := rfl
  have hBridge15 : (q11EdgeS003G012082P07LogP1 * (q11EdgeS003G012082P07LogY ^ 2)) = N3.frac (111871908050179011043962584787686388235016641) (986735770764655049526935233422859734592113908161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (986735770764655049526935233422859734592113908161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (986735770764655049526935233422859734592113908161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111871908050179011043962584787686388235016641 : Int) * 986735770764655049526935233422859734592113908161 = (111871908050179011043962584787686388235016641 : Int) * 986735770764655049526935233422859734592113908161 := rfl
  have hBridge19 : (q11EdgeS003G012082P07LogP1 * (q11EdgeS003G012082P07LogY ^ 2)) = q11EdgeS003G012082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 1 q11EdgeS003G012082P07LogP1 q11EdgeS003G012082P07LogP2 q11EdgeS003G012082P07LogP1_exact hBridge19
theorem q11EdgeS003G012082P07LogP3_exact : (q11EdgeS003G012082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P07LogP3 := by
  have hBridge1 : q11EdgeS003G012082P07LogP3 = N3.frac (1183263772190570526199119420554341647764936817759161305666076134561) (980169780150383940687411236879475988033518720323740559120793934149045409) := rfl
  have hBridge2 : q11EdgeS003G012082P07LogP2 = N3.frac (111871908050179011043962584787686388235016641) (986735770764655049526935233422859734592113908161) := rfl
  have hBridge3 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt4 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge8 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge10 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge9.trans hBridge8
  have hInt11 : (986735770764655049526935233422859734592113908161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (980169780150383940687411236879475988033518720323740559120793934149045409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111871908050179011043962584787686388235016641 : Int) * (10576951737158443281121 : Int) * (980169780150383940687411236879475988033518720323740559120793934149045409 : Int) = (1183263772190570526199119420554341647764936817759161305666076134561 : Int) * 986735770764655049526935233422859734592113908161 * 993345745833068461894369 := rfl
  have hBridge15 : (q11EdgeS003G012082P07LogP2 * (q11EdgeS003G012082P07LogY ^ 2)) = N3.frac (1183263772190570526199119420554341647764936817759161305666076134561) (980169780150383940687411236879475988033518720323740559120793934149045409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (980169780150383940687411236879475988033518720323740559120793934149045409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (980169780150383940687411236879475988033518720323740559120793934149045409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1183263772190570526199119420554341647764936817759161305666076134561 : Int) * 980169780150383940687411236879475988033518720323740559120793934149045409 = (1183263772190570526199119420554341647764936817759161305666076134561 : Int) * 980169780150383940687411236879475988033518720323740559120793934149045409 := rfl
  have hBridge19 : (q11EdgeS003G012082P07LogP2 * (q11EdgeS003G012082P07LogY ^ 2)) = q11EdgeS003G012082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 2 q11EdgeS003G012082P07LogP2 q11EdgeS003G012082P07LogP3 q11EdgeS003G012082P07LogP2_exact hBridge19
theorem q11EdgeS003G012082P07LogP4_exact : (q11EdgeS003G012082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P07LogP4 := by
  have hBridge1 : q11EdgeS003G012082P07LogP4 = N3.frac (12515323810787707416600265630970621368192332821646911865171009853446050193598237546922881) (973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921) := rfl
  have hBridge2 : q11EdgeS003G012082P07LogP3 = N3.frac (1183263772190570526199119420554341647764936817759161305666076134561) (980169780150383940687411236879475988033518720323740559120793934149045409) := rfl
  have hBridge3 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt4 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge8 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge10 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge9.trans hBridge8
  have hInt11 : (980169780150383940687411236879475988033518720323740559120793934149045409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1183263772190570526199119420554341647764936817759161305666076134561 : Int) * (10576951737158443281121 : Int) * (973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921 : Int) = (12515323810787707416600265630970621368192332821646911865171009853446050193598237546922881 : Int) * 980169780150383940687411236879475988033518720323740559120793934149045409 * 993345745833068461894369 := rfl
  have hBridge15 : (q11EdgeS003G012082P07LogP3 * (q11EdgeS003G012082P07LogY ^ 2)) = N3.frac (12515323810787707416600265630970621368192332821646911865171009853446050193598237546922881) (973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12515323810787707416600265630970621368192332821646911865171009853446050193598237546922881 : Int) * 973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921 = (12515323810787707416600265630970621368192332821646911865171009853446050193598237546922881 : Int) * 973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921 := rfl
  have hBridge19 : (q11EdgeS003G012082P07LogP3 * (q11EdgeS003G012082P07LogY ^ 2)) = q11EdgeS003G012082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 3 q11EdgeS003G012082P07LogP3 q11EdgeS003G012082P07LogP4 q11EdgeS003G012082P07LogP3_exact hBridge19
theorem q11EdgeS003G012082P07LogP5_exact : (q11EdgeS003G012082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P07LogP5 := by
  have hBridge1 : q11EdgeS003G012082P07LogP5 = N3.frac (132373975921611470267130943938815607225722363793532963089863419282305116793917078443495947224171536462790229601) (967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849) := rfl
  have hBridge2 : q11EdgeS003G012082P07LogP4 = N3.frac (12515323810787707416600265630970621368192332821646911865171009853446050193598237546922881) (973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921) := rfl
  have hBridge3 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt4 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge8 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge10 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge9.trans hBridge8
  have hInt11 : (973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12515323810787707416600265630970621368192332821646911865171009853446050193598237546922881 : Int) * (10576951737158443281121 : Int) * (967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849 : Int) = (132373975921611470267130943938815607225722363793532963089863419282305116793917078443495947224171536462790229601 : Int) * 973647481306517878743394491350310246372717542565630623582899669236027288781920658585693142401921 * 993345745833068461894369 := rfl
  have hBridge15 : (q11EdgeS003G012082P07LogP4 * (q11EdgeS003G012082P07LogY ^ 2)) = N3.frac (132373975921611470267130943938815607225722363793532963089863419282305116793917078443495947224171536462790229601) (967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132373975921611470267130943938815607225722363793532963089863419282305116793917078443495947224171536462790229601 : Int) * 967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849 = (132373975921611470267130943938815607225722363793532963089863419282305116793917078443495947224171536462790229601 : Int) * 967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849 := rfl
  have hBridge19 : (q11EdgeS003G012082P07LogP4 * (q11EdgeS003G012082P07LogY ^ 2)) = q11EdgeS003G012082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 4 q11EdgeS003G012082P07LogP4 q11EdgeS003G012082P07LogP5 q11EdgeS003G012082P07LogP4_exact hBridge19
theorem q11EdgeS003G012082P07LogP6_exact : (q11EdgeS003G012082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P07LogP6 := by
  have hBridge1 : q11EdgeS003G012082P07LogP6 = N3.frac (1400113154578658383361106862742978519685429759085201830708923154943363744964249675557975057227747298456131545203026141241723378662721) (960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281) := rfl
  have hBridge2 : q11EdgeS003G012082P07LogP5 = N3.frac (132373975921611470267130943938815607225722363793532963089863419282305116793917078443495947224171536462790229601) (967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849) := rfl
  have hBridge3 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hInt4 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge8 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge10 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge9.trans hBridge8
  have hInt11 : (967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132373975921611470267130943938815607225722363793532963089863419282305116793917078443495947224171536462790229601 : Int) * (10576951737158443281121 : Int) * (960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281 : Int) = (1400113154578658383361106862742978519685429759085201830708923154943363744964249675557975057227747298456131545203026141241723378662721 : Int) * 967168583496911585295524107561643339183172411647161823488742952107072136566487812628209698793314725433794960990444682849 * 993345745833068461894369 := rfl
  have hBridge15 : (q11EdgeS003G012082P07LogP5 * (q11EdgeS003G012082P07LogY ^ 2)) = N3.frac (1400113154578658383361106862742978519685429759085201830708923154943363744964249675557975057227747298456131545203026141241723378662721) (960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1400113154578658383361106862742978519685429759085201830708923154943363744964249675557975057227747298456131545203026141241723378662721 : Int) * 960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281 = (1400113154578658383361106862742978519685429759085201830708923154943363744964249675557975057227747298456131545203026141241723378662721 : Int) * 960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281 := rfl
  have hBridge19 : (q11EdgeS003G012082P07LogP5 * (q11EdgeS003G012082P07LogY ^ 2)) = q11EdgeS003G012082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07LogY ^ 2) 5 q11EdgeS003G012082P07LogP5 q11EdgeS003G012082P07LogP6 q11EdgeS003G012082P07LogP5_exact hBridge19
def q11EdgeS003G012082P07LogPositive : QI := ⟨((267199784559 : Rat) / 549755813888), ((534399569121 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P07LogPositive_exact : logPos q11EdgeS003G012082P07LogArgument q11EdgeS003G012082P07LogK = q11EdgeS003G012082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P07LogArgument q11EdgeS003G012082P07LogK q11EdgeS003G012082P07LogDown q11EdgeS003G012082P07LogUp q11EdgeS003G012082P07LogY q11EdgeS003G012082P07LogH0 q11EdgeS003G012082P07LogP6 q11EdgeS003G012082P07LogPositive
    q11EdgeS003G012082P07LogDown_exact q11EdgeS003G012082P07LogUp_exact q11EdgeS003G012082P07LogY_exact q11EdgeS003G012082P07LogH0_exact q11EdgeS003G012082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P07LogDown = N3.frac (446911505649) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G012082P07LogUp = N3.frac (893823011299) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082P07LogY = N3.frac (-102844308239) (996667319537) := rfl
  have hBridge7 : q11EdgeS003G012082P07LogH0 = N3.frac (3363210161335249873471038792773844558398413433978212100863671485406651966896153311924958936873718272359039300051735323658732) (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785) := rfl
  have hBridge8 : q11EdgeS003G012082P07LogP6 = N3.frac (1400113154578658383361106862742978519685429759085201830708923154943363744964249675557975057227747298456131545203026141241723378662721) (960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (446911505649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446911505648 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (996667319537 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996667319536 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102844308239 : Int) * 1 < (0 : Int) * 996667319537 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102844308238 rfl
  have hBridge16 : q11EdgeS003G012082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082P07LogY) = N3.frac (102844308239) (996667319537) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102844308239) (996667319537))
  have hInt18 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102844308239 : Int) * (3363210161335249873471038792773844558398413433978212100863671485406651966896153311924958936873718272359039300051735323658732 : Int) * (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 : Int) = (-345887022504899357803341262443559715580999267372613721311343188362396705144463615315011191341258425020539591452435476273203063051892948 : Int) * 996667319537 * 3351239141816798643048991032701094170269692406357415718388494329051004953202880270756746606318835523628099539831890826071785 := rfl
  have hBridge22 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0) = N3.frac (-345887022504899357803341262443559715580999267372613721311343188362396705144463615315011191341258425020539591452435476273203063051892948) (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-345887022504899357803341262443559715580999267372613721311343188362396705144463615315011191341258425020539591452435476273203063051892948 : Int) * (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 : Int) = (-691774045009798715606682524887119431161998534745227442622686376724793410288927230630022382682516850041079182904870952546406126103785896 : Int) * 1 * 3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) = N3.frac (-691774045009798715606682524887119431161998534745227442622686376724793410288927230630022382682516850041079182904870952546406126103785896) (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (957530982494260503844019882196198171382582679767986461423409613308733001671616059994604863137559491552815511168995821966325669275679691070359798023095438897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102844308239 : Int) * (1400113154578658383361106862742978519685429759085201830708923154943363744964249675557975057227747298456131545203026141241723378662721 : Int) * (957530982494260503844019882196198171382582679767986461423409613308733001671616059994604863137559491552815511168995821966325669275679691070359798023095438897 : Int) = (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319 : Int) * 996667319537 * 960732797920051988140841171260042552289145370471122468379458168818480106114618415627065197214342974407003039208146434579291180617712545943977281 := rfl
  have hBridge32 : ((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) = N3.frac (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319) (957530982494260503844019882196198171382582679767986461423409613308733001671616059994604863137559491552815511168995821966325669275679691070359798023095438897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (996667319537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102844308239 : Int) * (-102844308239 : Int) * (993345745833068461894369 : Int) = (10576951737158443281121 : Int) * 996667319537 * 996667319537 := rfl
  have hBridge37 : (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) = N3.frac (10576951737158443281121) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082P07LogY ^ 2) = (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogY) := pow_two q11EdgeS003G012082P07LogY
  have hBridge39 : (q11EdgeS003G012082P07LogY ^ 2) = N3.frac (10576951737158443281121) (993345745833068461894369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 993345745833068461894369 - (10576951737158443281121 : Int) * 1) * (993345745833068461894369 : Int) = (982768794095910018613248 : Int) * 1 * 993345745833068461894369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2)) = N3.frac (982768794095910018613248) (993345745833068461894369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (957530982494260503844019882196198171382582679767986461423409613308733001671616059994604863137559491552815511168995821966325669275679691070359798023095438897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (993345745833068461894369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (947335379371017584866862031174591442237523653578064685089647599474663333645190772780043792188724617500441774788482007616755097932293163211021204056570855424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (982768794095910018613248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319 : Int) * 993345745833068461894369 * (947335379371017584866862031174591442237523653578064685089647599474663333645190772780043792188724617500441774788482007616755097932293163211021204056570855424 : Int) = (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319 : Int) * 957530982494260503844019882196198171382582679767986461423409613308733001671616059994604863137559491552815511168995821966325669275679691070359798023095438897 * (982768794095910018613248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))) = N3.frac (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319) (947335379371017584866862031174591442237523653578064685089647599474663333645190772780043792188724617500441774788482007616755097932293163211021204056570855424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (947335379371017584866862031174591442237523653578064685089647599474663333645190772780043792188724617500441774788482007616755097932293163211021204056570855424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319 : Int) * (473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712 : Int) = (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319 : Int) * 1 * 947335379371017584866862031174591442237523653578064685089647599474663333645190772780043792188724617500441774788482007616755097932293163211021204056570855424 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2)))) = N3.frac (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319) (473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G012082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G012082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((893823011299 : Int) * 549755813888 - (446911505649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G012082P07LogUp - q11EdgeS003G012082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (893823011298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (446911505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (893823011298 : Int) = (1 : Int) * 1099511627776 * (446911505649 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082P07LogUp - q11EdgeS003G012082P07LogDown) / q11EdgeS003G012082P07LogDown) = N3.frac (1) (893823011298) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-691774045009798715606682524887119431161998534745227442622686376724793410288927230630022382682516850041079182904870952546406126103785896 : Int) * 473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712 - (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319 : Int) * 3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545) * (26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160 : Int) = (-5395666222239107456965349631852635149775077819755826304127975479993466415023237957205059087947821461118711896970633913501308745786155018177112695522284581753 : Int) * 3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 * 473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) = N3.frac (-5395666222239107456965349631852635149775077819755826304127975479993466415023237957205059087947821461118711896970633913501308745786155018177112695522284581753) (26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2484485905905054434188719354372145143655004546489408382412463091426204841160082459588165691870682428480353241604161759325100440324598501997288046985216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5395666222239107456965349631852635149775077819755826304127975479993466415023237957205059087947821461118711896970633913501308745786155018177112695522284581753 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160) * (2484485905905054434188719354372145143655004546489408382412463091426204841160082459588165691870682428480353241604161759325100440324598501997288046985216000000000000000000000 : Int) = (1207543571213992638602930995845494706410104786196394325034127983639423089741837283631810479000964513692570625615758920946625006127732592723239730243517815673235760416063447 : Int) * 26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) + ((q11EdgeS003G012082P07LogK : Rat) * L2.lo)) = N3.frac (1207543571213992638602930995845494706410104786196394325034127983639423089741837283631810479000964513692570625615758920946625006127732592723239730243517815673235760416063447) (2484485905905054434188719354372145143655004546489408382412463091426204841160082459588165691870682428480353241604161759325100440324598501997288046985216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-691774045009798715606682524887119431161998534745227442622686376724793410288927230630022382682516850041079182904870952546406126103785896 : Int) * 473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712 + (143993668838966196949471103036157147911484267460542007740955588834759657574600677668440131100204107986021921454391382305438549362761394142458319 : Int) * 3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545) * (26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160 : Int) = (-5395666222223268153393063350188193328441100533485563034707315859141961300251414394871853013404293046697689445092171502141325693732556777747208942166614166663 : Int) * 3340070532602024911886096749534549039609711407033728902028651884156590375664824802403067446678515188129593797617673793211386631094963545 * 473667689685508792433431015587295721118761826789032342544823799737331666822595386390021896094362308750220887394241003808377548966146581605510602028285427712 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) = N3.frac (-5395666222223268153393063350188193328441100533485563034707315859141961300251414394871853013404293046697689445092171502141325693732556777747208942166614166663) (26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (893823011298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8683907644234327861279568619100421553843966824465592946655102995184413891747582083817068095063308993754049602227751736486921731046020662767694370518566174720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5395666222223268153393063350188193328441100533485563034707315859141961300251414394871853013404293046697689445092171502141325693732556777747208942166614166663 : Int) * 893823011298 + (1 : Int) * 26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160) * (8683907644234327861279568619100421553843966824465592946655102995184413891747582083817068095063308993754049602227751736486921731046020662767694370518566174720 : Int) = (-1798555407398040584495603382105954429037552678926691986995334782251541014735286644669386753524510237140623967625784393440610463986829962600357191874060993581 : Int) * 26051722932702983583838705857301264661531900473396778839965308985553241675242746251451204285189926981262148806683255209460765193138061988303083111555698524160 * 893823011298 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) + ((q11EdgeS003G012082P07LogUp - q11EdgeS003G012082P07LogDown) / q11EdgeS003G012082P07LogDown)) = N3.frac (-1798555407398040584495603382105954429037552678926691986995334782251541014735286644669386753524510237140623967625784393440610463986829962600357191874060993581) (8683907644234327861279568619100421553843966824465592946655102995184413891747582083817068095063308993754049602227751736486921731046020662767694370518566174720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8683907644234327861279568619100421553843966824465592946655102995184413891747582083817068095063308993754049602227751736486921731046020662767694370518566174720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (828161968635018144729573118124048381218334848829802794137487697142068280386694153196055230623560809493451080534720586441700146774866167332429348995072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1798555407398040584495603382105954429037552678926691986995334782251541014735286644669386753524510237140623967625784393440610463986829962600357191874060993581 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8683907644234327861279568619100421553843966824465592946655102995184413891747582083817068095063308993754049602227751736486921731046020662767694370518566174720) * (828161968635018144729573118124048381218334848829802794137487697142068280386694153196055230623560809493451080534720586441700146774866167332429348995072000000000000000000000 : Int) = (402514523739427603202236840803283990826068841671617996389813769004794985680539164460422042762078830561488487295633027492078848739823713209124886795409807646182113973359971 : Int) * 8683907644234327861279568619100421553843966824465592946655102995184413891747582083817068095063308993754049602227751736486921731046020662767694370518566174720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) + ((q11EdgeS003G012082P07LogUp - q11EdgeS003G012082P07LogDown) / q11EdgeS003G012082P07LogDown)) + ((q11EdgeS003G012082P07LogK : Rat) * L2.hi)) = N3.frac (402514523739427603202236840803283990826068841671617996389813769004794985680539164460422042762078830561488487295633027492078848739823713209124886795409807646182113973359971) (828161968635018144729573118124048381218334848829802794137487697142068280386694153196055230623560809493451080534720586441700146774866167332429348995072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2484485905905054434188719354372145143655004546489408382412463091426204841160082459588165691870682428480353241604161759325100440324598501997288046985216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (534399569118 : Int) * 2484485905905054434188719354372145143655004546489408382412463091426204841160082459588165691870682428480353241604161759325100440324598501997288046985216000000000000000000000 ≤ (1207543571213992638602930995845494706410104786196394325034127983639423089741837283631810479000964513692570625615758920946625006127732592723239730243517815673235760416063447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536241049603042893983063850374893597255140828285240632852670837653141669672747352601713567615945166927178188710469509431726077479173750894241067175888252079067629063503872 rfl
  have hInt115 : (1207543571213992638602930995845494706410104786196394325034127983639423089741837283631810479000964513692570625615758920946625006127732592723239730243517815673235760416063447 : Int) * 1099511627776 < ((534399569118 : Int)+1) * 2484485905905054434188719354372145143655004546489408382412463091426204841160082459588165691870682428480353241604161759325100440324598501997288046985216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1948244856302011540205655503997251546399863718204167749559792253773063171487335106986452124254737261553175052893692249893374362845424751103046979809327747920932370936496127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) + ((q11EdgeS003G012082P07LogK : Rat) * L2.lo))) = N3.frac (534399569118) 1099511627776 := root129_rdn_cert (534399569118 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (828161968635018144729573118124048381218334848829802794137487697142068280386694153196055230623560809493451080534720586441700146774866167332429348995072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((534399569121 : Int)-1) * 828161968635018144729573118124048381218334848829802794137487697142068280386694153196055230623560809493451080534720586441700146774866167332429348995072000000000000000000000 < (402514523739427603202236840803283990826068841671617996389813769004794985680539164460422042762078830561488487295633027492078848739823713209124886795409807646182113973359971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94787380531985708868238526460759142868574668574341191937445790503525392002422836331248562874039824352265600124301487334419757733433071084184086672107206585776814210154495 rfl
  have hInt119 : (402514523739427603202236840803283990826068841671617996389813769004794985680539164460422042762078830561488487295633027492078848739823713209124886795409807646182113973359971 : Int) * 1099511627776 ≤ (534399569121 : Int) * 828161968635018144729573118124048381218334848829802794137487697142068280386694153196055230623560809493451080534720586441700146774866167332429348995072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 733374588103032435861334591663289238349760180255461602200041906638542888384271316864806667749520985141185480410419099107280389041433096248245262322964793414223185789845504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) + ((q11EdgeS003G012082P07LogUp - q11EdgeS003G012082P07LogDown) / q11EdgeS003G012082P07LogDown)) + ((q11EdgeS003G012082P07LogK : Rat) * L2.hi))) = N3.frac (534399569121) 1099511627776 := root129_rup_cert (534399569121 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082P07LogPositive.lo = N3.frac (267199784559) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G012082P07LogPositive.hi = N3.frac (534399569121) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (534399569118 : Int) * 549755813888 = (267199784559 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) + ((q11EdgeS003G012082P07LogK : Rat) * L2.lo))) = q11EdgeS003G012082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (534399569121 : Int) * 1099511627776 = (534399569121 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082P07LogY * q11EdgeS003G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P07LogY) * q11EdgeS003G012082P07LogP6) / ((1 : Rat) - (q11EdgeS003G012082P07LogY ^ 2))))) + ((q11EdgeS003G012082P07LogUp - q11EdgeS003G012082P07LogDown) / q11EdgeS003G012082P07LogDown)) + ((q11EdgeS003G012082P07LogK : Rat) * L2.hi))) = q11EdgeS003G012082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082P07LogValue : QI := ⟨((267199784559 : Rat) / 549755813888), ((534399569121 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P07LogValue_exact : logI q11EdgeS003G012082P07LogArgument = q11EdgeS003G012082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P07LogArgument q11EdgeS003G012082P07LogK q11EdgeS003G012082P07LogPositive q11EdgeS003G012082P07LogValue q11EdgeS003G012082P07LogK_exact q11EdgeS003G012082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P07LogArgument = N3.frac (651262961793852070214319583335540644533769) (400566549630600468072650209195135875390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (400566549630600468072650209195135875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400566549630600468072650209195135875390624 rfl
  have hInt7 : (0 : Int) * 400566549630600468072650209195135875390625 < (651262961793852070214319583335540644533769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651262961793852070214319583335540644533768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P07LogPositive.lo = N3.frac (267199784559) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G012082P07LogPositive.hi = N3.frac (534399569121) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G012082P07LogValue.lo = N3.frac (267199784559) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G012082P07LogValue.hi = N3.frac (534399569121) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (267199784559 : Int) * 549755813888 = (267199784559 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G012082P07LogPositive.lo = q11EdgeS003G012082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (534399569121 : Int) * 1099511627776 = (534399569121 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G012082P07LogPositive.hi = q11EdgeS003G012082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P07AtanMagnitude : Rat := ((3453260915452943303 : Rat) / 702818893750000000)
def q11EdgeS003G012082P07AtanReduced : Rat := ((702818893750000000 : Rat) / 3453260915452943303)
def q11EdgeS003G012082P07AtanRatio : Rat := ((-641985340452943303 : Rat) / 14515862555561773212)
def q11EdgeS003G012082P07AtanDown : Rat := ((-48627516553 : Rat) / 1099511627776)
def q11EdgeS003G012082P07AtanUp : Rat := ((-6078439569 : Rat) / 137438953472)
def q11EdgeS003G012082P07AtanIndex : Nat := 1
theorem q11EdgeS003G012082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P07AtanArgument = q11EdgeS003G012082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P07AtanArgument = N3.frac (3453260915452943303) (702818893750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (702818893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702818893749999999 rfl
  have hInt5 : (0 : Int) * 702818893750000000 ≤ (3453260915452943303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3453260915452943303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P07AtanMagnitude = N3.frac (3453260915452943303) (702818893750000000) := rfl
  have hInt8 : (702818893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (702818893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3453260915452943303 : Int) * 702818893750000000 = (3453260915452943303 : Int) * 702818893750000000 := rfl
  have hBridge11 : q11EdgeS003G012082P07AtanArgument = q11EdgeS003G012082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P07AtanMagnitude = q11EdgeS003G012082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P07AtanMagnitude = N3.frac (3453260915452943303) (702818893750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (702818893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702818893749999999 rfl
  have hInt5 : (1 : Int) * 702818893750000000 < (3453260915452943303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750442021702943302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (702818893750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 702818893750000000 * (3453260915452943303 : Int) = (702818893750000000 : Int) * 1 * (3453260915452943303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P07AtanMagnitude) = N3.frac (702818893750000000) (3453260915452943303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P07AtanReduced = N3.frac (702818893750000000) (3453260915452943303) := rfl
  have hInt14 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (702818893750000000 : Int) * 3453260915452943303 = (702818893750000000 : Int) * 3453260915452943303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P07AtanMagnitude) = q11EdgeS003G012082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P07AtanIndex_exact : atIdx q11EdgeS003G012082P07AtanReduced = q11EdgeS003G012082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P07AtanReduced = N3.frac (702818893750000000) (3453260915452943303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3453260915452943303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3453260915452943302 rfl
  have hInt12 : (1 : Int) * 3453260915452943303 ≤ (702818893750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2169290234547056697 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3453260915452943303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3453260915452943302 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (702818893750000000 : Int) * 8 < (3 : Int) * 3453260915452943303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4737231596358829908 rfl
  have hBridge25 : q11EdgeS003G012082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G012082P07AtanIndex]
theorem q11EdgeS003G012082P07AtanRatio_exact : (q11EdgeS003G012082P07AtanReduced - (q11EdgeS003G012082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P07AtanReduced * ((q11EdgeS003G012082P07AtanIndex : Rat) / 4)) = q11EdgeS003G012082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P07AtanReduced = N3.frac (702818893750000000) (3453260915452943303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G012082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G012082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13813043661811773212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((702818893750000000 : Int) * 4 - (1 : Int) * 3453260915452943303) * (13813043661811773212 : Int) = (-641985340452943303 : Int) * 3453260915452943303 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082P07AtanReduced - ((q11EdgeS003G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-641985340452943303) (13813043661811773212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (702818893750000000 : Int) * (1 : Int) * (3453260915452943303 : Int) = (175704723437500000 : Int) * 3453260915452943303 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082P07AtanReduced * ((q11EdgeS003G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (175704723437500000) (3453260915452943303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3453260915452943303 + (175704723437500000 : Int) * 1) * (3453260915452943303 : Int) = (3628965638890443303 : Int) * 1 * 3453260915452943303 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P07AtanReduced * ((q11EdgeS003G012082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3628965638890443303) (3453260915452943303) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13813043661811773212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3453260915452943303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14515862555561773212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3628965638890443303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-641985340452943303 : Int) * 3453260915452943303 * (14515862555561773212 : Int) = (-641985340452943303 : Int) * 13813043661811773212 * (3628965638890443303 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P07AtanReduced - ((q11EdgeS003G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P07AtanReduced * ((q11EdgeS003G012082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-641985340452943303) (14515862555561773212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P07AtanRatio = N3.frac (-641985340452943303) (14515862555561773212) := rfl
  have hInt35 : (14515862555561773212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14515862555561773212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-641985340452943303 : Int) * 14515862555561773212 = (-641985340452943303 : Int) * 14515862555561773212 := rfl
  have hBridge38 : ((q11EdgeS003G012082P07AtanReduced - ((q11EdgeS003G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P07AtanReduced * ((q11EdgeS003G012082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P07AtanDown_exact : rdn q11EdgeS003G012082P07AtanRatio = q11EdgeS003G012082P07AtanDown := by
  have hBridge1 : q11EdgeS003G012082P07AtanRatio = N3.frac (-641985340452943303) (14515862555561773212) := rfl
  have hInt2 : 0 < (14515862555561773212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-48627516553 : Int) * 14515862555561773212 ≤ (-641985340452943303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11907776868793994108 rfl
  have hInt4 : (-641985340452943303 : Int) * 1099511627776 < ((-48627516553 : Int)+1) * 14515862555561773212 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2608085686767779103 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P07AtanRatio) = N3.frac (-48627516553) 1099511627776 := root129_rdn_cert (-48627516553 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-48627516553 : Int) * 1099511627776 = (-48627516553 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P07AtanRatio) = q11EdgeS003G012082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P07AtanUp_exact : rup q11EdgeS003G012082P07AtanRatio = q11EdgeS003G012082P07AtanUp := by
  have hBridge1 : q11EdgeS003G012082P07AtanRatio = N3.frac (-641985340452943303) (14515862555561773212) := rfl
  have hInt2 : 0 < (14515862555561773212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-48627516552 : Int)-1) * 14515862555561773212 < (-641985340452943303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11907776868793994107 rfl
  have hInt4 : (-641985340452943303 : Int) * 1099511627776 ≤ (-48627516552 : Int) * 14515862555561773212 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2608085686767779104 rfl
  have hBridge5 : (rup q11EdgeS003G012082P07AtanRatio) = N3.frac (-48627516552) 1099511627776 := root129_rup_cert (-48627516552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P07AtanUp = N3.frac (-6078439569) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-48627516552 : Int) * 137438953472 = (-6078439569 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P07AtanRatio) = q11EdgeS003G012082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P07AtanH0 : Rat := ((116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249 : Rat) / (45 * 2 ^ 400))
def q11EdgeS003G012082P07AtanH1 : Rat := ((32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719 : Rat) / (45 * 2 ^ 320))
def q11EdgeS003G012082P07AtanH2 : Rat := ((15879440708795446584944568607668400836080957774985994770115677442520384969 : Rat) / (45 * 2 ^ 240))
def q11EdgeS003G012082P07AtanH3 : Rat := ((13133536078789486467759570509825358621402507140669 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G012082P07AtanH4 : Rat := ((1206991117951446392795605 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G012082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P07AtanP1 : Rat := ((2364635366112289001809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082P07AtanP2 : Rat := ((5591500414668999045793407574115261605272481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082P07AtanP3 : Rat := ((13221859630157844327681136563394528969099343551131995862946918129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082P07AtanP4 : Rat := ((31264876887243588279486446541544931743586013234982645844803744755992177219858255895361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082P07AtanP5 : Rat := ((73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082P07AtanP6 : Rat := ((174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082P07AtanH6_exact : hsum (-q11EdgeS003G012082P07AtanDown ^ 2) 6 0 = q11EdgeS003G012082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge8 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (-2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P07AtanH5_exact : hsum (-q11EdgeS003G012082P07AtanDown ^ 2) 5 1 = q11EdgeS003G012082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge8 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (-2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2364635366112289001809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH6)) = q11EdgeS003G012082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P07AtanDown ^ 2) 5 0 q11EdgeS003G012082P07AtanH6 q11EdgeS003G012082P07AtanH5 q11EdgeS003G012082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97cdb27e2564cf00 : q11EdgeS003G012082P07AtanH4 = N3.frac (1206991117951446392795605) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanH4_exact : hsum (-q11EdgeS003G012082P07AtanDown ^ 2) 4 2 = q11EdgeS003G012082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge8 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (-2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P07AtanH4 = N3.frac (1206991117951446392795605) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97cdb27e2564cf00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2364635366112289001809 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-214966851464753545619 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH5) = N3.frac (-214966851464753545619) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-214966851464753545619 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206991117951446392795605 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH5)) = N3.frac (1206991117951446392795605) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206991117951446392795605 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206991117951446392795605 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH5)) = q11EdgeS003G012082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P07AtanDown ^ 2) 4 1 q11EdgeS003G012082P07AtanH5 q11EdgeS003G012082P07AtanH4 q11EdgeS003G012082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f86fa61201cddb4b : q11EdgeS003G012082P07AtanH3 = N3.frac (13133536078789486467759570509825358621402507140669) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanH3_exact : hsum (-q11EdgeS003G012082P07AtanDown ^ 2) 3 3 = q11EdgeS003G012082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge8 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (-2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P07AtanH3 = N3.frac (13133536078789486467759570509825358621402507140669) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f86fa61201cddb4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P07AtanH4 = N3.frac (1206991117951446392795605) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97cdb27e2564cf00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2364635366112289001809 : Int) * (1206991117951446392795605 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2854093884091399439084712088741222214412249445 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH4) = N3.frac (-2854093884091399439084712088741222214412249445) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2854093884091399439084712088741222214412249445 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13133536078789486467759570509825358621402507140669 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH4)) = N3.frac (13133536078789486467759570509825358621402507140669) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13133536078789486467759570509825358621402507140669 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13133536078789486467759570509825358621402507140669 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH4)) = q11EdgeS003G012082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P07AtanDown ^ 2) 3 2 q11EdgeS003G012082P07AtanH4 q11EdgeS003G012082P07AtanH3 q11EdgeS003G012082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67b19da61ea6abf0 : q11EdgeS003G012082P07AtanH2 = N3.frac (15879440708795446584944568607668400836080957774985994770115677442520384969) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanH2_exact : hsum (-q11EdgeS003G012082P07AtanDown ^ 2) 2 4 = q11EdgeS003G012082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge8 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (-2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P07AtanH2 = N3.frac (15879440708795446584944568607668400836080957774985994770115677442520384969) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67b19da61ea6abf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P07AtanH3 = N3.frac (13133536078789486467759570509825358621402507140669) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f86fa61201cddb4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2364635366112289001809 : Int) * (13133536078789486467759570509825358621402507140669 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-4436574842002476261021779803573161273279459378915170595755673822638603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH3) = N3.frac (-4436574842002476261021779803573161273279459378915170595755673822638603) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-4436574842002476261021779803573161273279459378915170595755673822638603 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15879440708795446584944568607668400836080957774985994770115677442520384969 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH3)) = N3.frac (15879440708795446584944568607668400836080957774985994770115677442520384969) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15879440708795446584944568607668400836080957774985994770115677442520384969 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15879440708795446584944568607668400836080957774985994770115677442520384969 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH3)) = q11EdgeS003G012082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P07AtanDown ^ 2) 2 3 q11EdgeS003G012082P07AtanH3 q11EdgeS003G012082P07AtanH2 q11EdgeS003G012082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_255b065a7b4a3928 : q11EdgeS003G012082P07AtanH1 = N3.frac (32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanH1_exact : hsum (-q11EdgeS003G012082P07AtanDown ^ 2) 1 5 = q11EdgeS003G012082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge8 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (-2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P07AtanH1 = N3.frac (32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_255b065a7b4a3928
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P07AtanH2 = N3.frac (15879440708795446584944568607668400836080957774985994770115677442520384969) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67b19da61ea6abf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-2364635366112289001809 : Int) * (15879440708795446584944568607668400836080957774985994770115677442520384969 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-37549087094100906800999690223093882954212203266639385168172425773323318317114645655303417408921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH2) = N3.frac (-37549087094100906800999690223093882954212203266639385168172425773323318317114645655303417408921) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-37549087094100906800999690223093882954212203266639385168172425773323318317114645655303417408921 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH2)) = N3.frac (32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH2)) = q11EdgeS003G012082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P07AtanDown ^ 2) 1 4 q11EdgeS003G012082P07AtanH2 q11EdgeS003G012082P07AtanH1 q11EdgeS003G012082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ea4a7166a881618a : q11EdgeS003G012082P07AtanH0 = N3.frac (116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanH0_exact : hsum (-q11EdgeS003G012082P07AtanDown ^ 2) 0 6 = q11EdgeS003G012082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge8 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (-2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P07AtanH0 = N3.frac (116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea4a7166a881618a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P07AtanH1 = N3.frac (32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_255b065a7b4a3928
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-2364635366112289001809 : Int) * (32002256451719550329124325902320187836086355632083152164037451691559972568392493604689127886639719 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-75673667401131221654463539347603885589604344686900626442893594030165258522948072016340950327044076859847673753722251671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH1) = N3.frac (-75673667401131221654463539347603885589604344686900626442893594030165258522948072016340950327044076859847673753722251671) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-75673667401131221654463539347603885589604344686900626442893594030165258522948072016340950327044076859847673753722251671 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH1)) = N3.frac (116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P07AtanDown ^ 2)) * q11EdgeS003G012082P07AtanH1)) = q11EdgeS003G012082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P07AtanDown ^ 2) 0 5 q11EdgeS003G012082P07AtanH1 q11EdgeS003G012082P07AtanH0 q11EdgeS003G012082P07AtanH1_exact hBridge33
theorem q11EdgeS003G012082P07AtanP0_exact : (q11EdgeS003G012082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_34f94e4ffb55e185 : q11EdgeS003G012082P07AtanP1 = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanP1_exact : (q11EdgeS003G012082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P07AtanP1 = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34f94e4ffb55e185
  have hBridge2 : q11EdgeS003G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge10 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2364635366112289001809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P07AtanP0 * (q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2364635366112289001809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2364635366112289001809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P07AtanP0 * (q11EdgeS003G012082P07AtanDown ^ 2)) = q11EdgeS003G012082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07AtanDown ^ 2) 0 q11EdgeS003G012082P07AtanP0 q11EdgeS003G012082P07AtanP1 q11EdgeS003G012082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_20fbdd0fa265da9f : q11EdgeS003G012082P07AtanP2 = N3.frac (5591500414668999045793407574115261605272481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanP2_exact : (q11EdgeS003G012082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P07AtanP2 = N3.frac (5591500414668999045793407574115261605272481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20fbdd0fa265da9f
  have hBridge2 : q11EdgeS003G012082P07AtanP1 = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34f94e4ffb55e185
  have hBridge3 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge10 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2364635366112289001809 : Int) * (2364635366112289001809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5591500414668999045793407574115261605272481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P07AtanP1 * (q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (5591500414668999045793407574115261605272481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5591500414668999045793407574115261605272481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5591500414668999045793407574115261605272481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P07AtanP1 * (q11EdgeS003G012082P07AtanDown ^ 2)) = q11EdgeS003G012082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07AtanDown ^ 2) 1 q11EdgeS003G012082P07AtanP1 q11EdgeS003G012082P07AtanP2 q11EdgeS003G012082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b63a8b9049c3f578 : q11EdgeS003G012082P07AtanP3 = N3.frac (13221859630157844327681136563394528969099343551131995862946918129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanP3_exact : (q11EdgeS003G012082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P07AtanP3 = N3.frac (13221859630157844327681136563394528969099343551131995862946918129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b63a8b9049c3f578
  have hBridge2 : q11EdgeS003G012082P07AtanP2 = N3.frac (5591500414668999045793407574115261605272481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20fbdd0fa265da9f
  have hBridge3 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge10 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5591500414668999045793407574115261605272481 : Int) * (2364635366112289001809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13221859630157844327681136563394528969099343551131995862946918129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P07AtanP2 * (q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (13221859630157844327681136563394528969099343551131995862946918129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13221859630157844327681136563394528969099343551131995862946918129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13221859630157844327681136563394528969099343551131995862946918129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P07AtanP2 * (q11EdgeS003G012082P07AtanDown ^ 2)) = q11EdgeS003G012082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07AtanDown ^ 2) 2 q11EdgeS003G012082P07AtanP2 q11EdgeS003G012082P07AtanP3 q11EdgeS003G012082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_319f2cfb693c542f : q11EdgeS003G012082P07AtanP4 = N3.frac (31264876887243588279486446541544931743586013234982645844803744755992177219858255895361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanP4_exact : (q11EdgeS003G012082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P07AtanP4 = N3.frac (31264876887243588279486446541544931743586013234982645844803744755992177219858255895361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_319f2cfb693c542f
  have hBridge2 : q11EdgeS003G012082P07AtanP3 = N3.frac (13221859630157844327681136563394528969099343551131995862946918129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b63a8b9049c3f578
  have hBridge3 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge10 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13221859630157844327681136563394528969099343551131995862946918129 : Int) * (2364635366112289001809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31264876887243588279486446541544931743586013234982645844803744755992177219858255895361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P07AtanP3 * (q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (31264876887243588279486446541544931743586013234982645844803744755992177219858255895361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31264876887243588279486446541544931743586013234982645844803744755992177219858255895361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31264876887243588279486446541544931743586013234982645844803744755992177219858255895361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P07AtanP3 * (q11EdgeS003G012082P07AtanDown ^ 2)) = q11EdgeS003G012082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07AtanDown ^ 2) 3 q11EdgeS003G012082P07AtanP3 q11EdgeS003G012082P07AtanP4 q11EdgeS003G012082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91155b2e8c63eeb4 : q11EdgeS003G012082P07AtanP5 = N3.frac (73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanP5_exact : (q11EdgeS003G012082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P07AtanP5 = N3.frac (73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91155b2e8c63eeb4
  have hBridge2 : q11EdgeS003G012082P07AtanP4 = N3.frac (31264876887243588279486446541544931743586013234982645844803744755992177219858255895361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_319f2cfb693c542f
  have hBridge3 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge10 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31264876887243588279486446541544931743586013234982645844803744755992177219858255895361 : Int) * (2364635366112289001809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P07AtanP4 * (q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P07AtanP4 * (q11EdgeS003G012082P07AtanDown ^ 2)) = q11EdgeS003G012082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07AtanDown ^ 2) 4 q11EdgeS003G012082P07AtanP4 q11EdgeS003G012082P07AtanP5 q11EdgeS003G012082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2330451d2ce2d4c : q11EdgeS003G012082P07AtanP6 = N3.frac (174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanP6_exact : (q11EdgeS003G012082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P07AtanP6 = N3.frac (174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2330451d2ce2d4c
  have hBridge2 : q11EdgeS003G012082P07AtanP5 = N3.frac (73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91155b2e8c63eeb4
  have hBridge3 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48627516553 : Int) * (-48627516553 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2364635366112289001809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P07AtanDown ^ 2) = (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanDown) := pow_two q11EdgeS003G012082P07AtanDown
  have hBridge10 : (q11EdgeS003G012082P07AtanDown ^ 2) = N3.frac (2364635366112289001809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73930033604722884919766601383144438672234051192594344125165946440606916701571969248679128224083776243708049 : Int) * (2364635366112289001809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P07AtanP5 * (q11EdgeS003G012082P07AtanDown ^ 2)) = N3.frac (174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P07AtanP5 * (q11EdgeS003G012082P07AtanDown ^ 2)) = q11EdgeS003G012082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P07AtanDown ^ 2) 5 q11EdgeS003G012082P07AtanP5 q11EdgeS003G012082P07AtanP6 q11EdgeS003G012082P07AtanP5_exact hBridge19
def q11EdgeS003G012082P07AtanSeries : QI := ⟨((-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021 : Rat) / (585 * 2 ^ 520)), ((-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS003G012082P07AtanShifted : QI := ⟨((38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187 : Rat) / (55789947509765625 * 2 ^ 520)), ((38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS003G012082P07AtanPositive : QI := ⟨((262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651 : Rat) / (55789947509765625 * 2 ^ 520)), ((262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS003G012082P07AtanValue : QI := ⟨((1506347786397 : Rat) / 1099511627776), ((1506347786399 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2de410a91694191d : q11EdgeS003G012082P07AtanSeries.lo = N3.frac (-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da4e5ec37260c779 : q11EdgeS003G012082P07AtanSeries.hi = N3.frac (-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanSeries_exact : atser q11EdgeS003G012082P07AtanRatio = q11EdgeS003G012082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P07AtanRatio q11EdgeS003G012082P07AtanDown q11EdgeS003G012082P07AtanUp q11EdgeS003G012082P07AtanH0 q11EdgeS003G012082P07AtanP6 q11EdgeS003G012082P07AtanSeries
    q11EdgeS003G012082P07AtanDown_exact q11EdgeS003G012082P07AtanUp_exact q11EdgeS003G012082P07AtanH0_exact q11EdgeS003G012082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P07AtanDown = N3.frac (-48627516553) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P07AtanUp = N3.frac (-6078439569) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G012082P07AtanH0 = N3.frac (116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea4a7166a881618a
  have hBridge7 : q11EdgeS003G012082P07AtanP6 = N3.frac (174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2330451d2ce2d4c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-48627516553 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48627516552 rfl
  have hBridge11 : q11EdgeS003G012082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (-48627516553 : Int) * (116125570846509755312861899200787930459247156332628157450936777450298977732234905686317699947279158337755795065019914950249 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (-5646898118565227348752171697189332559049653986483054500439318430820890674473231277945807779803204499381127889395931625517885418971697 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanH0) = N3.frac (-5646898118565227348752171697189332559049653986483054500439318430820890674473231277945807779803204499381127889395931625517885418971697) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082P07AtanDown) = N3.frac (48627516553) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-48627516553) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (48627516553 : Int) * (174817572079597727988008336911907226693152407455637842342378352487194861219047653460251842552825893252717373752258218339028860641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8500944380055909151318066788685769568821592145300829791677207628959936834465777527534204201286290901073525104368624233411414086764957690473 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082P07AtanDown) * q11EdgeS003G012082P07AtanP6) = N3.frac (8500944380055909151318066788685769568821592145300829791677207628959936834465777527534204201286290901073525104368624233411414086764957690473) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8500944380055909151318066788685769568821592145300829791677207628959936834465777527534204201286290901073525104368624233411414086764957690473 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8500944380055909151318066788685769568821592145300829791677207628959936834465777527534204201286290901073525104368624233411414086764957690473 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082P07AtanDown) * q11EdgeS003G012082P07AtanP6) / (13 : Rat)) = N3.frac (8500944380055909151318066788685769568821592145300829791677207628959936834465777527534204201286290901073525104368624233411414086764957690473) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt33 : ((-5646898118565227348752171697189332559049653986483054500439318430820890674473231277945807779803204499381127889395931625517885418971697 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8500944380055909151318066788685769568821592145300829791677207628959936834465777527534204201286290901073525104368624233411414086764957690473 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanH0) - (((-q11EdgeS003G012082P07AtanDown) * q11EdgeS003G012082P07AtanP6) / (13 : Rat))) = N3.frac (-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt38 : ((-5646898118565227348752171697189332559049653986483054500439318430820890674473231277945807779803204499381127889395931625517885418971697 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8500944380055909151318066788685769568821592145300829791677207628959936834465777527534204201286290901073525104368624233411414086764957690473 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-88746852171468073418532782050577906116216014510310509224301819360716440135925364430463580589987962522237797134263424698340890754902386067891497127085360237451 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanH0) + (((-q11EdgeS003G012082P07AtanDown) * q11EdgeS003G012082P07AtanP6) / (13 : Rat))) = N3.frac (-88746852171468073418532782050577906116216014510310509224301819360716440135925364430463580589987962522237797134263424698340890754902386067891497127085360237451) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-6078439569 : Int) * 1099511627776 - (-48627516553 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G012082P07AtanUp - q11EdgeS003G012082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt48 : ((-88746852171468073418532782050577906116216014510310509224301819360716440135925364430463580589987962522237797134263424698340890754902386067891497127085360237451 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanH0) + (((-q11EdgeS003G012082P07AtanDown) * q11EdgeS003G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P07AtanUp - q11EdgeS003G012082P07AtanDown)) = N3.frac (-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082P07AtanSeries.lo = N3.frac (-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de410a91694191d
  have hBridge53 : q11EdgeS003G012082P07AtanSeries.hi = N3.frac (-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da4e5ec37260c779
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt56 : (-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanH0) - (((-q11EdgeS003G012082P07AtanDown) * q11EdgeS003G012082P07AtanP6) / (13 : Rat))) = q11EdgeS003G012082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt60 : (-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082P07AtanDown * q11EdgeS003G012082P07AtanH0) + (((-q11EdgeS003G012082P07AtanDown) * q11EdgeS003G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P07AtanUp - q11EdgeS003G012082P07AtanDown)) = q11EdgeS003G012082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_eb2d7596c6b14183 : q11EdgeS003G012082P07AtanShifted.lo = N3.frac (38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_216b314b2e58db4d : q11EdgeS003G012082P07AtanShifted.hi = N3.frac (38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanShifted_exact : atanS q11EdgeS003G012082P07AtanReduced = q11EdgeS003G012082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P07AtanReduced q11EdgeS003G012082P07AtanRatio q11EdgeS003G012082P07AtanIndex q11EdgeS003G012082P07AtanSeries q11EdgeS003G012082P07AtanShifted
    q11EdgeS003G012082P07AtanIndex_exact q11EdgeS003G012082P07AtanRatio_exact q11EdgeS003G012082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082P07AtanSeries.lo = N3.frac (-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de410a91694191d
  have hBridge9 : q11EdgeS003G012082P07AtanSeries.hi = N3.frac (-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da4e5ec37260c779
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((244978663126864154172 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-88746852171468074183617776255609729734842025492029770418245112437791121386874051036857895691907940000316175250029605794958150148078567074918764935931552380021 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G012082P07AtanSeries.lo) = N3.frac (38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((244978663126864154174 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-88746852169641850516597926595219671736787012221447579310842811237463833314544521963254017702217583451945654331134925943634867880508549002119113480181180484491 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G012082P07AtanSeries.hi) = N3.frac (38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082P07AtanShifted.lo = N3.frac (38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb2d7596c6b14183
  have hBridge21 : q11EdgeS003G012082P07AtanShifted.hi = N3.frac (38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216b314b2e58db4d
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G012082P07AtanSeries.lo) = q11EdgeS003G012082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G012082P07AtanSeries.hi) = q11EdgeS003G012082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6c57e279fbde370f : q11EdgeS003G012082P07AtanPositive.lo = N3.frac (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ed01f3e8fcdc5cc : q11EdgeS003G012082P07AtanPositive.hi = N3.frac (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P07AtanPositive_exact : atanP q11EdgeS003G012082P07AtanMagnitude = q11EdgeS003G012082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P07AtanMagnitude q11EdgeS003G012082P07AtanReduced q11EdgeS003G012082P07AtanShifted q11EdgeS003G012082P07AtanPositive
    q11EdgeS003G012082P07AtanReduced_exact q11EdgeS003G012082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P07AtanMagnitude = N3.frac (3453260915452943303) (702818893750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (702818893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702818893749999999 rfl
  have hInt7 : (1 : Int) * 702818893750000000 < (3453260915452943303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2750442021702943302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P07AtanShifted.lo = N3.frac (38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb2d7596c6b14183
  have hBridge24 : q11EdgeS003G012082P07AtanShifted.hi = N3.frac (38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216b314b2e58db4d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (38448225660735183877140849997364613295662674015452207596865939611544951618018802697152837541388595864365037056668374123150133052962173033909044284413070587522841291066595429 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P07AtanShifted.hi) = N3.frac (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (38448225660561021616032856271438551218968240303633054179325873765014884008534579312560073568917550814806185975899633396108411650819263566712449300479602137724223374334732187 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P07AtanShifted.lo) = N3.frac (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P07AtanPositive.lo = N3.frac (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c57e279fbde370f
  have hBridge46 : q11EdgeS003G012082P07AtanPositive.hi = N3.frac (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ed01f3e8fcdc5cc
  have hInt47 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P07AtanShifted.hi) = q11EdgeS003G012082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P07AtanShifted.lo) = q11EdgeS003G012082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P07AtanValue_exact : atanI q11EdgeS003G012082P07AtanArgument = q11EdgeS003G012082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P07AtanArgument q11EdgeS003G012082P07AtanMagnitude q11EdgeS003G012082P07AtanPositive q11EdgeS003G012082P07AtanValue
    q11EdgeS003G012082P07AtanMagnitude_exact q11EdgeS003G012082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P07AtanArgument = N3.frac (3453260915452943303) (702818893750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (702818893750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 702818893749999999 rfl
  have hInt7 : (0 : Int) * 702818893750000000 ≤ (3453260915452943303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3453260915452943303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P07AtanPositive.lo = N3.frac (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c57e279fbde370f
  have hBridge10 : q11EdgeS003G012082P07AtanPositive.hi = N3.frac (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ed01f3e8fcdc5cc
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (1506347786397 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) ≤ (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20757080012997083637880537221960228973594304958915841144879915456841918123190440161104462533022125840904636532620536543200907400504582982349254204772953310038405157985714176 rfl
  have hInt13 : (262348826007582958070560041273614587443680609282365020427650713981605920514250049934127759181986564544552843800446601128930765849112269763585809897127383232522417406753482651 : Int) * 1099511627776 < ((1506347786397 : Int)+1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 170736270548927215757891060042454321431079254734603449039892629576781908966483021299566837868043267352422234488841727610838302107429712511270464659205542689961594842014285823 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P07AtanPositive.lo) = N3.frac (1506347786397) 1099511627776 := root129_rdn_cert (1506347786397 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1506347786399 : Int)-1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) < (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20757161711817531083776620503131453208247564494656865259253901200126444409480966820168119254891195720303192291588565412653070205330047934999663991640174883289832836927848447 rfl
  have hInt17 : (262348826007757120332625501752350271017353900980506246597214147626603584574658136043888642289905976901415051383220668821939121606362490551552600928600523159789133917805238373 : Int) * 1099511627776 ≤ (1506347786399 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170736188850106768311994976761283097196425995198862424925518643833497382680192494640503181146174197473023678729873698741386139302604247558620054872338321116710167163072151552 rfl
  have hBridge18 : (rup q11EdgeS003G012082P07AtanPositive.hi) = N3.frac (1506347786399) 1099511627776 := root129_rup_cert (1506347786399 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P07AtanValue.lo = N3.frac (1506347786397) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G012082P07AtanValue.hi = N3.frac (1506347786399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1506347786397 : Int) * 1099511627776 = (1506347786397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P07AtanPositive.lo) = q11EdgeS003G012082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1506347786399 : Int) * 1099511627776 = (1506347786399 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P07AtanPositive.hi) = q11EdgeS003G012082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P07 : EV := ⟨⟨((-82111592313 : Rat) / 137438953472), ((-656892738501 : Rat) / 1099511627776)⟩, ⟨((267199784559 : Rat) / 1099511627776), ((534399569121 : Rat) / 2199023255552)⟩, ⟨((1506347786397 : Rat) / 1099511627776), ((1506347786399 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G012082P07AtU_exact : edge q11EdgeS003G012082P07U q11EdgeS003G012082Y = q11EdgeS003G012082P07 := by
  refine q11Edge082_exact q11EdgeS003G012082P07U q11EdgeS003G012082Y q11EdgeS003G012082P07LogArgument q11EdgeS003G012082P07AtanArgument q11EdgeS003G012082P07LogValue q11EdgeS003G012082P07AtanValue q11EdgeS003G012082P07
    q11EdgeS003G012082P07LogArgument_exact q11EdgeS003G012082P07AtanArgument_exact q11EdgeS003G012082P07LogValue_exact q11EdgeS003G012082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P07U = N3.frac (790796749638724016387) (632903270358591580625) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (632903270358591580625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632903270358591580624 rfl
  have hInt18 : (0 : Int) * 632903270358591580625 ≤ (790796749638724016387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 790796749638724016387 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P07LogValue.lo = N3.frac (267199784559) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G012082P07LogValue.hi = N3.frac (534399569121) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (267199784559 : Int) * (1099511627776 : Int) = (267199784559 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.lo) = N3.frac (267199784559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (534399569121 : Int) * (2199023255552 : Int) = (534399569121 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.hi) = N3.frac (534399569121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P07AtanValue.lo = N3.frac (1506347786397) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G012082P07AtanValue.hi = N3.frac (1506347786399) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((267199784559 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-832311843217 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.lo) - (1 : Rat)) = N3.frac (-832311843217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (632903270358591580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (790796749638724016387 : Int) * (-832311843217 : Int) * (695884505016728840039762493440000 : Int) = (-658189500301818864919029282796979 : Int) * 632903270358591580625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.lo) - (1 : Rat))) = N3.frac (-658189500301818864919029282796979) (695884505016728840039762493440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (1506347786397 : Int) * (8698556312709110500497031168 : Int) = (3030499222849636149687421875 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P07AtanValue.lo) = N3.frac (3030499222849636149687421875) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (695884505016728840039762493440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-658189500301818864919029282796979 : Int) * 8698556312709110500497031168 + (3030499222849636149687421875 : Int) * 695884505016728840039762493440000) * (695884505016728840039762493440000 : Int) = (-415749562473847972944035532796979 : Int) * 695884505016728840039762493440000 * 8698556312709110500497031168 := rfl
  have hBridge57 : ((q11EdgeS003G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P07AtanValue.lo)) = N3.frac (-415749562473847972944035532796979) (695884505016728840039762493440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((534399569121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1664623686431 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1664623686431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (632903270358591580625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (37615378649552910272419594240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (790796749638724016387 : Int) * (-1664623686431 : Int) * (37615378649552910272419594240000 : Int) = (-35577810827061225394301145771481 : Int) * 632903270358591580625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.hi) - (1 : Rat))) = N3.frac (-35577810827061225394301145771481) (37615378649552910272419594240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (1506347786399 : Int) * (8698556312709110500497031168 : Int) = (3030499222853659787854140625 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P07AtanValue.hi) = N3.frac (3030499222853659787854140625) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (37615378649552910272419594240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1391769010033457680079524986880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-35577810827061225394301145771481 : Int) * 8698556312709110500497031168 + (3030499222853659787854140625 : Int) * 37615378649552910272419594240000) * (1391769010033457680079524986880000 : Int) = (-831499124944679773532479893544797 : Int) * 37615378649552910272419594240000 * 8698556312709110500497031168 := rfl
  have hBridge77 : ((q11EdgeS003G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P07AtanValue.hi)) = N3.frac (-831499124944679773532479893544797) (1391769010033457680079524986880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (695884505016728840039762493440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-656892738504 : Int) * 695884505016728840039762493440000 ≤ (-415749562473847972944035532796979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159143903660432949559120988471296 rfl
  have hInt80 : (-415749562473847972944035532796979 : Int) * 1099511627776 < ((-656892738504 : Int)+1) * 695884505016728840039762493440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536740601356295890480641504968703 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P07AtanValue.lo))) = N3.frac (-656892738504) 1099511627776 := root129_rdn_cert (-656892738504 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1391769010033457680079524986880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-656892738501 : Int)-1) * 1391769010033457680079524986880000 < (-831499124944679773532479893544797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 851066363602972413507876608278527 rfl
  have hInt84 : (-831499124944679773532479893544797 : Int) * 1099511627776 ≤ (-656892738501 : Int) * 1391769010033457680079524986880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540702646430485266571648378601472 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P07AtanValue.hi))) = N3.frac (-656892738501) 1099511627776 := root129_rup_cert (-656892738501 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P07.g.lo = N3.frac (-82111592313) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-656892738504 : Int) * 137438953472 = (-82111592313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P07AtanValue.lo))) = q11EdgeS003G012082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P07.g.hi = N3.frac (-656892738501) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-656892738501 : Int) * 1099511627776 = (-656892738501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P07AtanValue.hi))) = q11EdgeS003G012082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P07.l.lo = N3.frac (267199784559) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (267199784559 : Int) * 1099511627776 = (267199784559 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.lo) = q11EdgeS003G012082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P07.l.hi = N3.frac (534399569121) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (534399569121 : Int) * 2199023255552 = (534399569121 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P07LogValue.hi) = q11EdgeS003G012082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P07.a.lo = N3.frac (1506347786397) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1506347786397 : Int) * 1099511627776 = (1506347786397 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G012082P07AtanValue.lo = q11EdgeS003G012082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P07.a.hi = N3.frac (1506347786399) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1506347786399 : Int) * 1099511627776 = (1506347786399 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G012082P07AtanValue.hi = q11EdgeS003G012082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P07_exact : edge (q11EdgeS003G012082X - pinnedEdge 7) q11EdgeS003G012082Y = q11EdgeS003G012082P07 := by
  rw [q11EdgeS003G012082P07U_exact]
  exact q11EdgeS003G012082P07AtU_exact

end Li2Lean.P0.Q11Data
end
