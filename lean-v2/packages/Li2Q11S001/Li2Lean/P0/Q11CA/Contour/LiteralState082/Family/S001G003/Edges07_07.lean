/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082P07U : Rat := ((49999196942057777867 : Rat) / 39106015180318555625)
def q11EdgeS001G003082P07LogArgument : Rat := ((2508833677550232093432550609959915069689 : Rat) / 1529280423283305314613950252686219140625)
def q11EdgeS001G003082P07AtanArgument : Rat := ((49999196942057777867 : Rat) / 2985629364062500000)
theorem q11EdgeS001G003082P07U_exact : q11EdgeS001G003082X - pinnedEdge 7 = q11EdgeS001G003082P07U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39106015180318555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (36 : Int) * 312848121442548445000) * (39106015180318555625 : Int) = (49999196942057777867 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 7) = N3.frac (49999196942057777867) (39106015180318555625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P07U = N3.frac (49999196942057777867) (39106015180318555625) := rfl
  have hInt9 : (39106015180318555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39106015180318555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49999196942057777867 : Int) * 39106015180318555625 = (49999196942057777867 : Int) * 39106015180318555625 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 7) = q11EdgeS001G003082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P07LogArgument_exact : q11EdgeS001G003082P07U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P07LogArgument := by
  have hBridge1 : q11EdgeS001G003082P07U = N3.frac (49999196942057777867) (39106015180318555625) := rfl
  have hInt2 : (39106015180318555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39106015180318555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49999196942057777867 : Int) * (49999196942057777867 : Int) * (1529280423283305314613950252686219140625 : Int) = (2499919694850679845266046703709915069689 : Int) * 39106015180318555625 * 39106015180318555625 := rfl
  have hBridge6 : (q11EdgeS001G003082P07U * q11EdgeS001G003082P07U) = N3.frac (2499919694850679845266046703709915069689) (1529280423283305314613950252686219140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07U ^ 2) = (q11EdgeS001G003082P07U * q11EdgeS001G003082P07U) := pow_two q11EdgeS001G003082P07U
  have hBridge8 : (q11EdgeS001G003082P07U ^ 2) = N3.frac (2499919694850679845266046703709915069689) (1529280423283305314613950252686219140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2499919694850679845266046703709915069689 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 1529280423283305314613950252686219140625) * (1529280423283305314613950252686219140625 : Int) = (2508833677550232093432550609959915069689 : Int) * 1529280423283305314613950252686219140625 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P07U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (2508833677550232093432550609959915069689) (1529280423283305314613950252686219140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P07LogArgument = N3.frac (2508833677550232093432550609959915069689) (1529280423283305314613950252686219140625) := rfl
  have hInt23 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2508833677550232093432550609959915069689 : Int) * 1529280423283305314613950252686219140625 = (2508833677550232093432550609959915069689 : Int) * 1529280423283305314613950252686219140625 := rfl
  have hBridge26 : ((q11EdgeS001G003082P07U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P07AtanArgument_exact : q11EdgeS001G003082P07U / q11EdgeS001G003082Y = q11EdgeS001G003082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P07U = N3.frac (49999196942057777867) (39106015180318555625) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (39106015180318555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2985629364062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49999196942057777867 : Int) * 62569624288509689 * (2985629364062500000 : Int) = (49999196942057777867 : Int) * 39106015180318555625 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P07U / q11EdgeS001G003082Y) = N3.frac (49999196942057777867) (2985629364062500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P07AtanArgument = N3.frac (49999196942057777867) (2985629364062500000) := rfl
  have hInt10 : (2985629364062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2985629364062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49999196942057777867 : Int) * 2985629364062500000 = (49999196942057777867 : Int) * 2985629364062500000 := rfl
  have hBridge13 : (q11EdgeS001G003082P07U / q11EdgeS001G003082Y) = q11EdgeS001G003082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P07LogK : Int := 1
def q11EdgeS001G003082P07LogDown : Rat := ((225473019747 : Rat) / 274877906944)
def q11EdgeS001G003082P07LogUp : Rat := ((901892078989 : Rat) / 1099511627776)
def q11EdgeS001G003082P07LogY : Rat := ((-49404887197 : Rat) / 500350926691)
theorem q11EdgeS001G003082P07LogK_exact : logRed q11EdgeS001G003082P07LogArgument = q11EdgeS001G003082P07LogK := by
  have hBridge1 : q11EdgeS001G003082P07LogArgument = N3.frac (2508833677550232093432550609959915069689) (1529280423283305314613950252686219140625) := rfl
  have hInt2 : (1529280423283305314613950252686219140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-27846786549265732916883693092878616041 : Int) * 2508833677550232093432550609959915069689 + (45683548185595451143060537270530861954 : Int) * 1529280423283305314613950252686219140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P07LogArgument.num = (2508833677550232093432550609959915069689 : Int) ∧ q11EdgeS001G003082P07LogArgument.den = (1529280423283305314613950252686219140625 : Nat) := N3.canonical hInt2 (-27846786549265732916883693092878616041) (45683548185595451143060537270530861954) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2508833677550232093432550609959915069689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2508833677550232093432550609959915069689 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2508833677550232093432550609959915069689 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1529280423283305314613950252686219140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1529280423283305314613950252686219140625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1529280423283305314613950252686219140625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2508833677550232093432550609959915069689 : Int) * 1 * (1529280423283305314613950252686219140625 : Int) = (2508833677550232093432550609959915069689 : Int) * 1529280423283305314613950252686219140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P07LogArgument / pow2z (0 : Int)) = N3.frac (2508833677550232093432550609959915069689) (1529280423283305314613950252686219140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1529280423283305314613950252686219140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529280423283305314613950252686219140624 rfl
  have hInt41 : (4 : Int) * 1529280423283305314613950252686219140625 < (2508833677550232093432550609959915069689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1409379339517475021841850819134868646566 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G003082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2508833677550232093432550609959915069689 : Int) - (Nat.log2 1529280423283305314613950252686219140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G003082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G003082P07LogDown_exact : rdn (q11EdgeS001G003082P07LogArgument / pow2z q11EdgeS001G003082P07LogK) = q11EdgeS001G003082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogArgument = N3.frac (2508833677550232093432550609959915069689) (1529280423283305314613950252686219140625) := rfl
  have hInt10 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3058560846566610629227900505372438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2508833677550232093432550609959915069689 : Int) * 1 * (3058560846566610629227900505372438281250 : Int) = (2508833677550232093432550609959915069689 : Int) * 1529280423283305314613950252686219140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P07LogArgument / pow2z q11EdgeS001G003082P07LogK) = N3.frac (2508833677550232093432550609959915069689) (3058560846566610629227900505372438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3058560846566610629227900505372438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901892078988 : Int) * 3058560846566610629227900505372438281250 ≤ (2508833677550232093432550609959915069689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1246254837569816375763671673184908706664 rfl
  have hInt18 : (2508833677550232093432550609959915069689 : Int) * 1099511627776 < ((901892078988 : Int)+1) * 3058560846566610629227900505372438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1812306008996794253464228832187529574585 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P07LogArgument / pow2z q11EdgeS001G003082P07LogK)) = N3.frac (901892078988) 1099511627776 := root129_rdn_cert (901892078988 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P07LogDown = N3.frac (225473019747) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901892078988 : Int) * 274877906944 = (225473019747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P07LogArgument / pow2z q11EdgeS001G003082P07LogK)) = q11EdgeS001G003082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P07LogUp_exact : rup (q11EdgeS001G003082P07LogArgument / pow2z q11EdgeS001G003082P07LogK) = q11EdgeS001G003082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G003082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogArgument = N3.frac (2508833677550232093432550609959915069689) (1529280423283305314613950252686219140625) := rfl
  have hInt10 : (1529280423283305314613950252686219140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3058560846566610629227900505372438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2508833677550232093432550609959915069689 : Int) * 1 * (3058560846566610629227900505372438281250 : Int) = (2508833677550232093432550609959915069689 : Int) * 1529280423283305314613950252686219140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P07LogArgument / pow2z q11EdgeS001G003082P07LogK) = N3.frac (2508833677550232093432550609959915069689) (3058560846566610629227900505372438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3058560846566610629227900505372438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901892078989 : Int)-1) * 3058560846566610629227900505372438281250 < (2508833677550232093432550609959915069689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246254837569816375763671673184908706663 rfl
  have hInt18 : (2508833677550232093432550609959915069689 : Int) * 1099511627776 ≤ (901892078989 : Int) * 3058560846566610629227900505372438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1812306008996794253464228832187529574586 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P07LogArgument / pow2z q11EdgeS001G003082P07LogK)) = N3.frac (901892078989) 1099511627776 := root129_rup_cert (901892078989 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P07LogUp = N3.frac (901892078989) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901892078989 : Int) * 1099511627776 = (901892078989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P07LogArgument / pow2z q11EdgeS001G003082P07LogK)) = q11EdgeS001G003082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P07LogY_exact : logCoordinate q11EdgeS001G003082P07LogDown = q11EdgeS001G003082P07LogY := by
  have hBridge1 : q11EdgeS001G003082P07LogDown = N3.frac (225473019747) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225473019747 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49404887197 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P07LogDown - (1 : Rat)) = N3.frac (-49404887197) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225473019747 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500350926691 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P07LogDown + (1 : Rat)) = N3.frac (500350926691) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49404887197 : Int) * 274877906944 * (500350926691 : Int) = (-49404887197 : Int) * 274877906944 * (500350926691 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P07LogDown - (1 : Rat)) / (q11EdgeS001G003082P07LogDown + (1 : Rat))) = N3.frac (-49404887197) (500350926691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P07LogDown = ((q11EdgeS001G003082P07LogDown - (1 : Rat)) / (q11EdgeS001G003082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P07LogDown = N3.frac (-49404887197) (500350926691) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt23 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49404887197 : Int) * 500350926691 = (-49404887197 : Int) * 500350926691 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P07LogDown = q11EdgeS001G003082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P07LogH0 : Rat := ((488393295458465645248659244020865902641365908099754859417135360672349145443792230225172494920070461314921604427080672084 : Rat) / 486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495)
def q11EdgeS001G003082P07LogH1 : Rat := ((651977297234941983667703654542670724875795213295150987180050458912365366726679663549899179928421 : Rat) / 1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895)
def q11EdgeS001G003082P07LogH2 : Rat := ((1564301176299559054068784321765382526872905489284824168489501905370471584 : Rat) / 7767002586101514045889188840624887411792995095422698130041502164287662295)
def q11EdgeS001G003082P07LogH3 : Rat := ((893188100985271039451944120959524694362696016425 : Rat) / 6204889167469915525878516603298723164960874646739)
def q11EdgeS001G003082P07LogH4 : Rat := ((2775829134156501668955572 : Rat) / 24784753934213703164738619)
def q11EdgeS001G003082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P07LogP1 : Rat := ((2440842878948294516809 : Rat) / 250351049840542456209481)
def q11EdgeS001G003082P07LogP2 : Rat := ((5957713959712598720098660363214014783542481 : Rat) / 62675648156261772988671884881805284494554289361)
def q11EdgeS001G003082P07LogP3 : Rat := ((14541843693375342993536623500677492140138610946716717745220063129 : Rat) / 15690914315356594032099371395201792751096959788732723495033337705631641)
def q11EdgeS001G003082P07LogP4 : Rat := ((35494355625754372365302442342126540857778622955280977373957777530335940996287531635361 : Rat) / 3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321)
def q11EdgeS001G003082P07LogP5 : Rat := ((86636145171980895982780034085058748625459433069306661756571554011295462871314084538891408683943961073283049 : Rat) / 983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401)
def q11EdgeS001G003082P07LogP6 : Rat := ((211465218002560236535685458798482174401268283119293091744571883924955683094736090439529798446276176303294151392197475990745270641 : Rat) / 246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881)
theorem q11EdgeS001G003082P07LogH6_exact : hsum (q11EdgeS001G003082P07LogY ^ 2) 6 0 = q11EdgeS001G003082P07LogH6 := by
  have hBridge1 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt2 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge6 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge8 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P07LogH5_exact : hsum (q11EdgeS001G003082P07LogY ^ 2) 5 1 = q11EdgeS001G003082P07LogH5 := by
  have hBridge1 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt2 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge6 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge8 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2440842878948294516809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250351049840542456209481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH6)) = q11EdgeS001G003082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 5 0 q11EdgeS001G003082P07LogH6 q11EdgeS001G003082P07LogH5 q11EdgeS001G003082P07LogH6_exact hBridge32
theorem q11EdgeS001G003082P07LogH4_exact : hsum (q11EdgeS001G003082P07LogY ^ 2) 4 2 = q11EdgeS001G003082P07LogH4 := by
  have hBridge1 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt2 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge6 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge8 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogH4 = N3.frac (2775829134156501668955572) (24784753934213703164738619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2753861548245967018304291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2440842878948294516809 : Int) * (1 : Int) * (2753861548245967018304291 : Int) = (2440842878948294516809 : Int) * 250351049840542456209481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH5) = N3.frac (2440842878948294516809) (2753861548245967018304291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2753861548245967018304291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24784753934213703164738619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2753861548245967018304291 + (2440842878948294516809 : Int) * 9) * (24784753934213703164738619 : Int) = (2775829134156501668955572 : Int) * 9 * 2753861548245967018304291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH5)) = N3.frac (2775829134156501668955572) (24784753934213703164738619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24784753934213703164738619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24784753934213703164738619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2775829134156501668955572 : Int) * 24784753934213703164738619 = (2775829134156501668955572 : Int) * 24784753934213703164738619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH5)) = q11EdgeS001G003082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 4 1 q11EdgeS001G003082P07LogH5 q11EdgeS001G003082P07LogH4 q11EdgeS001G003082P07LogH5_exact hBridge32
theorem q11EdgeS001G003082P07LogH3_exact : hsum (q11EdgeS001G003082P07LogY ^ 2) 3 3 = q11EdgeS001G003082P07LogH3 := by
  have hBridge1 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt2 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge6 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge8 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogH3 = N3.frac (893188100985271039451944120959524694362696016425) (6204889167469915525878516603298723164960874646739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P07LogH4 = N3.frac (2775829134156501668955572) (24784753934213703164738619) := rfl
  have hInt19 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24784753934213703164738619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6204889167469915525878516603298723164960874646739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2440842878948294516809 : Int) * (2775829134156501668955572 : Int) * (6204889167469915525878516603298723164960874646739 : Int) = (6775362775283107183584606202564242225428209748 : Int) * 250351049840542456209481 * 24784753934213703164738619 := rfl
  have hBridge23 : ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH4) = N3.frac (6775362775283107183584606202564242225428209748) (6204889167469915525878516603298723164960874646739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6204889167469915525878516603298723164960874646739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6204889167469915525878516603298723164960874646739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6204889167469915525878516603298723164960874646739 + (6775362775283107183584606202564242225428209748 : Int) * 7) * (6204889167469915525878516603298723164960874646739 : Int) = (893188100985271039451944120959524694362696016425 : Int) * 7 * 6204889167469915525878516603298723164960874646739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH4)) = N3.frac (893188100985271039451944120959524694362696016425) (6204889167469915525878516603298723164960874646739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6204889167469915525878516603298723164960874646739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6204889167469915525878516603298723164960874646739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (893188100985271039451944120959524694362696016425 : Int) * 6204889167469915525878516603298723164960874646739 = (893188100985271039451944120959524694362696016425 : Int) * 6204889167469915525878516603298723164960874646739 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH4)) = q11EdgeS001G003082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 3 2 q11EdgeS001G003082P07LogH4 q11EdgeS001G003082P07LogH3 q11EdgeS001G003082P07LogH4_exact hBridge32
theorem q11EdgeS001G003082P07LogH2_exact : hsum (q11EdgeS001G003082P07LogY ^ 2) 2 4 = q11EdgeS001G003082P07LogH2 := by
  have hBridge1 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt2 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge6 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge8 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogH2 = N3.frac (1564301176299559054068784321765382526872905489284824168489501905370471584) (7767002586101514045889188840624887411792995095422698130041502164287662295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P07LogH3 = N3.frac (893188100985271039451944120959524694362696016425) (6204889167469915525878516603298723164960874646739) := rfl
  have hInt19 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6204889167469915525878516603298723164960874646739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1553400517220302809177837768124977482358599019084539626008300432857532459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2440842878948294516809 : Int) * (893188100985271039451944120959524694362696016425 : Int) * (1553400517220302809177837768124977482358599019084539626008300432857532459 : Int) = (2180131815851248978189310728081008902861294040056908496240294502587825 : Int) * 250351049840542456209481 * 6204889167469915525878516603298723164960874646739 := rfl
  have hBridge23 : ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH3) = N3.frac (2180131815851248978189310728081008902861294040056908496240294502587825) (1553400517220302809177837768124977482358599019084539626008300432857532459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1553400517220302809177837768124977482358599019084539626008300432857532459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7767002586101514045889188840624887411792995095422698130041502164287662295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1553400517220302809177837768124977482358599019084539626008300432857532459 + (2180131815851248978189310728081008902861294040056908496240294502587825 : Int) * 5) * (7767002586101514045889188840624887411792995095422698130041502164287662295 : Int) = (1564301176299559054068784321765382526872905489284824168489501905370471584 : Int) * 5 * 1553400517220302809177837768124977482358599019084539626008300432857532459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH3)) = N3.frac (1564301176299559054068784321765382526872905489284824168489501905370471584) (7767002586101514045889188840624887411792995095422698130041502164287662295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7767002586101514045889188840624887411792995095422698130041502164287662295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7767002586101514045889188840624887411792995095422698130041502164287662295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1564301176299559054068784321765382526872905489284824168489501905370471584 : Int) * 7767002586101514045889188840624887411792995095422698130041502164287662295 = (1564301176299559054068784321765382526872905489284824168489501905370471584 : Int) * 7767002586101514045889188840624887411792995095422698130041502164287662295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH3)) = q11EdgeS001G003082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 2 3 q11EdgeS001G003082P07LogH3 q11EdgeS001G003082P07LogH2 q11EdgeS001G003082P07LogH3_exact hBridge32
theorem q11EdgeS001G003082P07LogH1_exact : hsum (q11EdgeS001G003082P07LogY ^ 2) 1 5 = q11EdgeS001G003082P07LogH1 := by
  have hBridge1 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt2 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge6 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge8 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogH1 = N3.frac (651977297234941983667703654542670724875795213295150987180050458912365366726679663549899179928421) (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P07LogH2 = N3.frac (1564301176299559054068784321765382526872905489284824168489501905370471584) (7767002586101514045889188840624887411792995095422698130041502164287662295) := rfl
  have hInt19 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7767002586101514045889188840624887411792995095422698130041502164287662295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2440842878948294516809 : Int) * (1564301176299559054068784321765382526872905489284824168489501905370471584 : Int) * (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 : Int) = (3818213386701219339786949809717013261521913179871961753855148805325222930050154944885744855456 : Int) * 250351049840542456209481 * 7767002586101514045889188840624887411792995095422698130041502164287662295 := rfl
  have hBridge23 : ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH2) = N3.frac (3818213386701219339786949809717013261521913179871961753855148805325222930050154944885744855456) (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 + (3818213386701219339786949809717013261521913179871961753855148805325222930050154944885744855456 : Int) * 3) * (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 : Int) = (651977297234941983667703654542670724875795213295150987180050458912365366726679663549899179928421 : Int) * 3 * 1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH2)) = N3.frac (651977297234941983667703654542670724875795213295150987180050458912365366726679663549899179928421) (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (651977297234941983667703654542670724875795213295150987180050458912365366726679663549899179928421 : Int) * 1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 = (651977297234941983667703654542670724875795213295150987180050458912365366726679663549899179928421 : Int) * 1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH2)) = q11EdgeS001G003082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 1 4 q11EdgeS001G003082P07LogH2 q11EdgeS001G003082P07LogH1 q11EdgeS001G003082P07LogH2_exact hBridge32
theorem q11EdgeS001G003082P07LogH0_exact : hsum (q11EdgeS001G003082P07LogY ^ 2) 0 6 = q11EdgeS001G003082P07LogH0 := by
  have hBridge1 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt2 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge6 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge8 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P07LogH0 = N3.frac (488393295458465645248659244020865902641365908099754859417135360672349145443792230225172494920070461314921604427080672084) (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P07LogH1 = N3.frac (651977297234941983667703654542670724875795213295150987180050458912365366726679663549899179928421) (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895) := rfl
  have hInt19 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2440842878948294516809 : Int) * (651977297234941983667703654542670724875795213295150987180050458912365366726679663549899179928421 : Int) * (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 : Int) = (1591374143191863729630353863958363192615327573876442197324455764407483934927214452478550388461305280126525343401328589 : Int) * 250351049840542456209481 * 1944477251544722292983750114198861134842819900345837076278585930321120431389888525815040305218895 := rfl
  have hBridge23 : ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH1) = N3.frac (1591374143191863729630353863958363192615327573876442197324455764407483934927214452478550388461305280126525343401328589) (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 + (1591374143191863729630353863958363192615327573876442197324455764407483934927214452478550388461305280126525343401328589 : Int) * 1) * (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 : Int) = (488393295458465645248659244020865902641365908099754859417135360672349145443792230225172494920070461314921604427080672084 : Int) * 1 * 486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH1)) = N3.frac (488393295458465645248659244020865902641365908099754859417135360672349145443792230225172494920070461314921604427080672084) (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (488393295458465645248659244020865902641365908099754859417135360672349145443792230225172494920070461314921604427080672084 : Int) * 486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 = (488393295458465645248659244020865902641365908099754859417135360672349145443792230225172494920070461314921604427080672084 : Int) * 486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P07LogY ^ 2) * q11EdgeS001G003082P07LogH1)) = q11EdgeS001G003082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 0 5 q11EdgeS001G003082P07LogH1 q11EdgeS001G003082P07LogH0 q11EdgeS001G003082P07LogH1_exact hBridge32
theorem q11EdgeS001G003082P07LogP0_exact : (q11EdgeS001G003082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P07LogP0 := by
  have hBridge1 : q11EdgeS001G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P07LogP1_exact : (q11EdgeS001G003082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P07LogP1 := by
  have hBridge1 : q11EdgeS001G003082P07LogP1 = N3.frac (2440842878948294516809) (250351049840542456209481) := rfl
  have hBridge2 : q11EdgeS001G003082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt4 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge8 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge10 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2440842878948294516809 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 1 * 250351049840542456209481 := rfl
  have hBridge15 : (q11EdgeS001G003082P07LogP0 * (q11EdgeS001G003082P07LogY ^ 2)) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2440842878948294516809 : Int) * 250351049840542456209481 = (2440842878948294516809 : Int) * 250351049840542456209481 := rfl
  have hBridge19 : (q11EdgeS001G003082P07LogP0 * (q11EdgeS001G003082P07LogY ^ 2)) = q11EdgeS001G003082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 0 q11EdgeS001G003082P07LogP0 q11EdgeS001G003082P07LogP1 q11EdgeS001G003082P07LogP0_exact hBridge19
theorem q11EdgeS001G003082P07LogP2_exact : (q11EdgeS001G003082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P07LogP2 := by
  have hBridge1 : q11EdgeS001G003082P07LogP2 = N3.frac (5957713959712598720098660363214014783542481) (62675648156261772988671884881805284494554289361) := rfl
  have hBridge2 : q11EdgeS001G003082P07LogP1 = N3.frac (2440842878948294516809) (250351049840542456209481) := rfl
  have hBridge3 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt4 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge8 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge10 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge9.trans hBridge8
  have hInt11 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62675648156261772988671884881805284494554289361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2440842878948294516809 : Int) * (2440842878948294516809 : Int) * (62675648156261772988671884881805284494554289361 : Int) = (5957713959712598720098660363214014783542481 : Int) * 250351049840542456209481 * 250351049840542456209481 := rfl
  have hBridge15 : (q11EdgeS001G003082P07LogP1 * (q11EdgeS001G003082P07LogY ^ 2)) = N3.frac (5957713959712598720098660363214014783542481) (62675648156261772988671884881805284494554289361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62675648156261772988671884881805284494554289361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62675648156261772988671884881805284494554289361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5957713959712598720098660363214014783542481 : Int) * 62675648156261772988671884881805284494554289361 = (5957713959712598720098660363214014783542481 : Int) * 62675648156261772988671884881805284494554289361 := rfl
  have hBridge19 : (q11EdgeS001G003082P07LogP1 * (q11EdgeS001G003082P07LogY ^ 2)) = q11EdgeS001G003082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 1 q11EdgeS001G003082P07LogP1 q11EdgeS001G003082P07LogP2 q11EdgeS001G003082P07LogP1_exact hBridge19
theorem q11EdgeS001G003082P07LogP3_exact : (q11EdgeS001G003082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P07LogP3 := by
  have hBridge1 : q11EdgeS001G003082P07LogP3 = N3.frac (14541843693375342993536623500677492140138610946716717745220063129) (15690914315356594032099371395201792751096959788732723495033337705631641) := rfl
  have hBridge2 : q11EdgeS001G003082P07LogP2 = N3.frac (5957713959712598720098660363214014783542481) (62675648156261772988671884881805284494554289361) := rfl
  have hBridge3 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt4 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge8 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge10 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge9.trans hBridge8
  have hInt11 : (62675648156261772988671884881805284494554289361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15690914315356594032099371395201792751096959788732723495033337705631641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5957713959712598720098660363214014783542481 : Int) * (2440842878948294516809 : Int) * (15690914315356594032099371395201792751096959788732723495033337705631641 : Int) = (14541843693375342993536623500677492140138610946716717745220063129 : Int) * 62675648156261772988671884881805284494554289361 * 250351049840542456209481 := rfl
  have hBridge15 : (q11EdgeS001G003082P07LogP2 * (q11EdgeS001G003082P07LogY ^ 2)) = N3.frac (14541843693375342993536623500677492140138610946716717745220063129) (15690914315356594032099371395201792751096959788732723495033337705631641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15690914315356594032099371395201792751096959788732723495033337705631641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15690914315356594032099371395201792751096959788732723495033337705631641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14541843693375342993536623500677492140138610946716717745220063129 : Int) * 15690914315356594032099371395201792751096959788732723495033337705631641 = (14541843693375342993536623500677492140138610946716717745220063129 : Int) * 15690914315356594032099371395201792751096959788732723495033337705631641 := rfl
  have hBridge19 : (q11EdgeS001G003082P07LogP2 * (q11EdgeS001G003082P07LogY ^ 2)) = q11EdgeS001G003082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 2 q11EdgeS001G003082P07LogP2 q11EdgeS001G003082P07LogP3 q11EdgeS001G003082P07LogP2_exact hBridge19
theorem q11EdgeS001G003082P07LogP4_exact : (q11EdgeS001G003082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P07LogP4 := by
  have hBridge1 : q11EdgeS001G003082P07LogP4 = N3.frac (35494355625754372365302442342126540857778622955280977373957777530335940996287531635361) (3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321) := rfl
  have hBridge2 : q11EdgeS001G003082P07LogP3 = N3.frac (14541843693375342993536623500677492140138610946716717745220063129) (15690914315356594032099371395201792751096959788732723495033337705631641) := rfl
  have hBridge3 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt4 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge8 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge10 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge9.trans hBridge8
  have hInt11 : (15690914315356594032099371395201792751096959788732723495033337705631641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14541843693375342993536623500677492140138610946716717745220063129 : Int) * (2440842878948294516809 : Int) * (3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321 : Int) = (35494355625754372365302442342126540857778622955280977373957777530335940996287531635361 : Int) * 15690914315356594032099371395201792751096959788732723495033337705631641 * 250351049840542456209481 := rfl
  have hBridge15 : (q11EdgeS001G003082P07LogP3 * (q11EdgeS001G003082P07LogY ^ 2)) = N3.frac (35494355625754372365302442342126540857778622955280977373957777530335940996287531635361) (3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35494355625754372365302442342126540857778622955280977373957777530335940996287531635361 : Int) * 3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321 = (35494355625754372365302442342126540857778622955280977373957777530335940996287531635361 : Int) * 3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321 := rfl
  have hBridge19 : (q11EdgeS001G003082P07LogP3 * (q11EdgeS001G003082P07LogY ^ 2)) = q11EdgeS001G003082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 3 q11EdgeS001G003082P07LogP3 q11EdgeS001G003082P07LogP4 q11EdgeS001G003082P07LogP3_exact hBridge19
theorem q11EdgeS001G003082P07LogP5_exact : (q11EdgeS001G003082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P07LogP5 := by
  have hBridge1 : q11EdgeS001G003082P07LogP5 = N3.frac (86636145171980895982780034085058748625459433069306661756571554011295462871314084538891408683943961073283049) (983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401) := rfl
  have hBridge2 : q11EdgeS001G003082P07LogP4 = N3.frac (35494355625754372365302442342126540857778622955280977373957777530335940996287531635361) (3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321) := rfl
  have hBridge3 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt4 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge8 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge10 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge9.trans hBridge8
  have hInt11 : (3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35494355625754372365302442342126540857778622955280977373957777530335940996287531635361 : Int) * (2440842878948294516809 : Int) * (983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401 : Int) = (86636145171980895982780034085058748625459433069306661756571554011295462871314084538891408683943961073283049 : Int) * 3928236871807519783805555786260325524934989697668357729855729152163879659373512173363717788321 * 250351049840542456209481 := rfl
  have hBridge15 : (q11EdgeS001G003082P07LogP4 * (q11EdgeS001G003082P07LogY ^ 2)) = N3.frac (86636145171980895982780034085058748625459433069306661756571554011295462871314084538891408683943961073283049) (983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86636145171980895982780034085058748625459433069306661756571554011295462871314084538891408683943961073283049 : Int) * 983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401 = (86636145171980895982780034085058748625459433069306661756571554011295462871314084538891408683943961073283049 : Int) * 983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401 := rfl
  have hBridge19 : (q11EdgeS001G003082P07LogP4 * (q11EdgeS001G003082P07LogY ^ 2)) = q11EdgeS001G003082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 4 q11EdgeS001G003082P07LogP4 q11EdgeS001G003082P07LogP5 q11EdgeS001G003082P07LogP4_exact hBridge19
theorem q11EdgeS001G003082P07LogP6_exact : (q11EdgeS001G003082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P07LogP6 := by
  have hBridge1 : q11EdgeS001G003082P07LogP6 = N3.frac (211465218002560236535685458798482174401268283119293091744571883924955683094736090439529798446276176303294151392197475990745270641) (246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881) := rfl
  have hBridge2 : q11EdgeS001G003082P07LogP5 = N3.frac (86636145171980895982780034085058748625459433069306661756571554011295462871314084538891408683943961073283049) (983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401) := rfl
  have hBridge3 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hInt4 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge8 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge10 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge9.trans hBridge8
  have hInt11 : (983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86636145171980895982780034085058748625459433069306661756571554011295462871314084538891408683943961073283049 : Int) * (2440842878948294516809 : Int) * (246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881 : Int) = (211465218002560236535685458798482174401268283119293091744571883924955683094736090439529798446276176303294151392197475990745270641 : Int) * 983438224879340972765714929609914221108587031365410943878405868500892245472454577318573625316382133403626422391271401 * 250351049840542456209481 := rfl
  have hBridge15 : (q11EdgeS001G003082P07LogP5 * (q11EdgeS001G003082P07LogY ^ 2)) = N3.frac (211465218002560236535685458798482174401268283119293091744571883924955683094736090439529798446276176303294151392197475990745270641) (246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211465218002560236535685458798482174401268283119293091744571883924955683094736090439529798446276176303294151392197475990745270641 : Int) * 246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881 = (211465218002560236535685458798482174401268283119293091744571883924955683094736090439529798446276176303294151392197475990745270641 : Int) * 246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881 := rfl
  have hBridge19 : (q11EdgeS001G003082P07LogP5 * (q11EdgeS001G003082P07LogY ^ 2)) = q11EdgeS001G003082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07LogY ^ 2) 5 q11EdgeS001G003082P07LogP5 q11EdgeS001G003082P07LogP6 q11EdgeS001G003082P07LogP5_exact hBridge19
def q11EdgeS001G003082P07LogPositive : QI := ⟨((272140486741 : Rat) / 549755813888), ((136070243371 : Rat) / 274877906944)⟩
theorem q11EdgeS001G003082P07LogPositive_exact : logPos q11EdgeS001G003082P07LogArgument q11EdgeS001G003082P07LogK = q11EdgeS001G003082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P07LogArgument q11EdgeS001G003082P07LogK q11EdgeS001G003082P07LogDown q11EdgeS001G003082P07LogUp q11EdgeS001G003082P07LogY q11EdgeS001G003082P07LogH0 q11EdgeS001G003082P07LogP6 q11EdgeS001G003082P07LogPositive
    q11EdgeS001G003082P07LogDown_exact q11EdgeS001G003082P07LogUp_exact q11EdgeS001G003082P07LogY_exact q11EdgeS001G003082P07LogH0_exact q11EdgeS001G003082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P07LogDown = N3.frac (225473019747) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G003082P07LogUp = N3.frac (901892078989) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P07LogY = N3.frac (-49404887197) (500350926691) := rfl
  have hBridge7 : q11EdgeS001G003082P07LogH0 = N3.frac (488393295458465645248659244020865902641365908099754859417135360672349145443792230225172494920070461314921604427080672084) (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495) := rfl
  have hBridge8 : q11EdgeS001G003082P07LogP6 = N3.frac (211465218002560236535685458798482174401268283119293091744571883924955683094736090439529798446276176303294151392197475990745270641) (246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225473019747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225473019746 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500350926691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500350926690 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49404887197 : Int) * 1 < (0 : Int) * 500350926691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49404887196 rfl
  have hBridge16 : q11EdgeS001G003082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082P07LogY) = N3.frac (49404887197) (500350926691) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49404887197) (500350926691))
  have hInt18 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49404887197 : Int) * (488393295458465645248659244020865902641365908099754859417135360672349145443792230225172494920070461314921604427080672084 : Int) * (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 : Int) = (-24129015669896587602209828966342176634260267035669857452856165662897319607649901638179701021393136672555454159618176416328966908548 : Int) * 500350926691 * 486801921315273781519028890156907539448750580525878417219810904907941661508865015772693944531609156034795079083679343495 := rfl
  have hBridge22 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0) = N3.frac (-24129015669896587602209828966342176634260267035669857452856165662897319607649901638179701021393136672555454159618176416328966908548) (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24129015669896587602209828966342176634260267035669857452856165662897319607649901638179701021393136672555454159618176416328966908548 : Int) * (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 : Int) = (-48258031339793175204419657932684353268520534071339714905712331325794639215299803276359402042786273345110908319236352832657933817096 : Int) * 1 * 243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) = N3.frac (-48258031339793175204419657932684353268520534071339714905712331325794639215299803276359402042786273345110908319236352832657933817096) (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123188795858914349220190611055795548654107029905202361417120496088263015874222256672880468899581330535381323319395522425763435256937344456982940341646771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49404887197 : Int) * (211465218002560236535685458798482174401268283119293091744571883924955683094736090439529798446276176303294151392197475990745270641 : Int) * (123188795858914349220190611055795548654107029905202361417120496088263015874222256672880468899581330535381323319395522425763435256937344456982940341646771 : Int) = (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277 : Int) * 500350926691 * 246204792051862492030950351558675551900671856739679759101718505761245515099139849976763773523300250733983552300276721754827371948046780352881 := rfl
  have hBridge32 : ((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) = N3.frac (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277) (123188795858914349220190611055795548654107029905202361417120496088263015874222256672880468899581330535381323319395522425763435256937344456982940341646771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500350926691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49404887197 : Int) * (-49404887197 : Int) * (250351049840542456209481 : Int) = (2440842878948294516809 : Int) * 500350926691 * 500350926691 := rfl
  have hBridge37 : (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) = N3.frac (2440842878948294516809) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082P07LogY ^ 2) = (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogY) := pow_two q11EdgeS001G003082P07LogY
  have hBridge39 : (q11EdgeS001G003082P07LogY ^ 2) = N3.frac (2440842878948294516809) (250351049840542456209481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250351049840542456209481 - (2440842878948294516809 : Int) * 1) * (250351049840542456209481 : Int) = (247910206961594161692672 : Int) * 1 * 250351049840542456209481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2)) = N3.frac (247910206961594161692672) (250351049840542456209481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (123188795858914349220190611055795548654107029905202361417120496088263015874222256672880468899581330535381323319395522425763435256937344456982940341646771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250351049840542456209481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (121987744394061443836718610512833752034013884093865601935796174569953697136017640025281141070283281416740300550521630702903021950185942669600974702641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247910206961594161692672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277 : Int) * 250351049840542456209481 * (121987744394061443836718610512833752034013884093865601935796174569953697136017640025281141070283281416740300550521630702903021950185942669600974702641152 : Int) = (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277 : Int) * 123188795858914349220190611055795548654107029905202361417120496088263015874222256672880468899581330535381323319395522425763435256937344456982940341646771 * (247910206961594161692672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))) = N3.frac (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277) (121987744394061443836718610512833752034013884093865601935796174569953697136017640025281141070283281416740300550521630702903021950185942669600974702641152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (121987744394061443836718610512833752034013884093865601935796174569953697136017640025281141070283281416740300550521630702903021950185942669600974702641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277 : Int) * (60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576 : Int) = (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277 : Int) * 1 * 121987744394061443836718610512833752034013884093865601935796174569953697136017640025281141070283281416740300550521630702903021950185942669600974702641152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2)))) = N3.frac (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277) (60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G003082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G003082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G003082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901892078989 : Int) * 274877906944 - (225473019747 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G003082P07LogUp - q11EdgeS001G003082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901892078988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225473019747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (901892078988 : Int) = (1 : Int) * 1099511627776 * (225473019747 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082P07LogUp - q11EdgeS001G003082P07LogDown) / q11EdgeS001G003082P07LogDown) = N3.frac (1) (901892078988) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-48258031339793175204419657932684353268520534071339714905712331325794639215299803276359402042786273345110908319236352832657933817096 : Int) * 60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576 - (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277 : Int) * 243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045) * (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) = (-1993943089502927699089661877346710935838919909404348879701121236977628366619247468606937606874750796339910926968310310968421132248599352829275325314327457 : Int) * 243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 * 60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) = N3.frac (-1993943089502927699089661877346710935838919909404348879701121236977628366619247468606937606874750796339910926968310310968421132248599352829275325314327457) (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1993943089502927699089661877346710935838919909404348879701121236977628366619247468606937606874750796339910926968310310968421132248599352829275325314327457 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040) * (959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 : Int) = (475109334029195481893769422149818781220851606830738390402933928773537365821275552988102531262131125867794880273411062071584568514230688131128357948753503307827980752943 : Int) * 10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) + ((q11EdgeS001G003082P07LogK : Rat) * L2.lo)) = N3.frac (475109334029195481893769422149818781220851606830738390402933928773537365821275552988102531262131125867794880273411062071584568514230688131128357948753503307827980752943) (959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-48258031339793175204419657932684353268520534071339714905712331325794639215299803276359402042786273345110908319236352832657933817096 : Int) * 60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576 + (10447415241505502143243178157012202981109940541242534492021945862370213136519516412649759841958420354972732009041356807270885911979840883277 : Int) * 243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045) * (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) = (-1993943089499480052059965061639440687047105882420582599322511200595261124484665298271886166458576375592064648251169309405437484502199960478321977822846047 : Int) * 243571792445056502155421974840409935757986992268247484162728718114475890381326855953497746559914793163430132859805590651617752725045 * 60993872197030721918359305256416876017006942046932800967898087284976848568008820012640570535141640708370150275260815351451510975092971334800487351320576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) = N3.frac (-1993943089499480052059965061639440687047105882420582599322511200595261124484665298271886166458576375592064648251169309405437484502199960478321977822846047) (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901892078988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1993943089499480052059965061639440687047105882420582599322511200595261124484665298271886166458576375592064648251169309405437484502199960478321977822846047 : Int) * 901892078988 + (1 : Int) * 10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040) * (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) = (-1993943089488321301310315807734057317542900063825233104894932237355653681429500746449291181760904101263696322478544916831423618211355570318886424168143967 : Int) * 10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 * 901892078988 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) + ((q11EdgeS001G003082P07LogUp - q11EdgeS001G003082P07LogDown) / q11EdgeS001G003082P07LogDown)) = N3.frac (-1993943089488321301310315807734057317542900063825233104894932237355653681429500746449291181760904101263696322478544916831423618211355570318886424168143967) (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1993943089488321301310315807734057317542900063825233104894932237355653681429500746449291181760904101263696322478544916831423618211355570318886424168143967 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040) * (959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 : Int) = (475109334030588456536466762020764109686556441859045786275907861522305084837298226266879425366856787181643404236200956638490409276622905485271348104648148070843926226897 : Int) * 10063988912510069116529285367308784542806145437743912159703184402021180013721455302085694138298370716881074795418034532989499310890340270242080412967895040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) + ((q11EdgeS001G003082P07LogUp - q11EdgeS001G003082P07LogDown) / q11EdgeS001G003082P07LogDown)) + ((q11EdgeS001G003082P07LogK : Rat) * L2.hi)) = N3.frac (475109334030588456536466762020764109686556441859045786275907861522305084837298226266879425366856787181643404236200956638490409276622905485271348104648148070843926226897) (959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544280973482 : Int) * 959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 ≤ (475109334029195481893769422149818781220851606830738390402933928773537365821275552988102531262131125867794880273411062071584568514230688131128357948753503307827980752943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 375368912500639558998480511287520554788599618558560740088330060783542709566584763171373061395411996278313541935348278227829599821580338470964936844543520667556032544768 rfl
  have hInt115 : (475109334029195481893769422149818781220851606830738390402933928773537365821275552988102531262131125867794880273411062071584568514230688131128357948753503307827980752943 : Int) * 1099511627776 < ((544280973482 : Int)+1) * 959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584407862145172391354120098235183049223522100586633519526918085466340943475393624860175833324510137823656634324458787067342072130699731856992255859456479332443967455231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) + ((q11EdgeS001G003082P07LogK : Rat) * L2.lo))) = N3.frac (544280973482) 1099511627776 := root129_rdn_cert (544280973482 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544280973484 : Int)-1) * 959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 < (475109334030588456536466762020764109686556441859045786275907861522305084837298226266879425366856787181643404236200956638490409276622905485271348104648148070843926226897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947183954697671761454083770994928703904285773806559803087030707963337578595608246564314251783151255598402395217600729312377674677055231910672609085479491778378383491071 rfl
  have hInt119 : (475109334030588456536466762020764109686556441859045786275907861522305084837298226266879425366856787181643404236200956638490409276622905485271348104648148070843926226897 : Int) * 1099511627776 ≤ (544280973484 : Int) * 959776774645811950352600609522703604012121719145194259615248146249883653041978388031548894719922134101970176259807065295171671952280070327957192704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12592819948140188898516838527774900107835945338634456528217438286546074446370141467234642936770878503567781042206335982793997275224838417284583618520508221621616508928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) + ((q11EdgeS001G003082P07LogUp - q11EdgeS001G003082P07LogDown) / q11EdgeS001G003082P07LogDown)) + ((q11EdgeS001G003082P07LogK : Rat) * L2.hi))) = N3.frac (544280973484) 1099511627776 := root129_rup_cert (544280973484 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082P07LogPositive.lo = N3.frac (272140486741) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G003082P07LogPositive.hi = N3.frac (136070243371) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544280973482 : Int) * 549755813888 = (272140486741 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) + ((q11EdgeS001G003082P07LogK : Rat) * L2.lo))) = q11EdgeS001G003082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544280973484 : Int) * 274877906944 = (136070243371 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082P07LogY * q11EdgeS001G003082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P07LogY) * q11EdgeS001G003082P07LogP6) / ((1 : Rat) - (q11EdgeS001G003082P07LogY ^ 2))))) + ((q11EdgeS001G003082P07LogUp - q11EdgeS001G003082P07LogDown) / q11EdgeS001G003082P07LogDown)) + ((q11EdgeS001G003082P07LogK : Rat) * L2.hi))) = q11EdgeS001G003082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082P07LogValue : QI := ⟨((272140486741 : Rat) / 549755813888), ((136070243371 : Rat) / 274877906944)⟩
theorem q11EdgeS001G003082P07LogValue_exact : logI q11EdgeS001G003082P07LogArgument = q11EdgeS001G003082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P07LogArgument q11EdgeS001G003082P07LogK q11EdgeS001G003082P07LogPositive q11EdgeS001G003082P07LogValue q11EdgeS001G003082P07LogK_exact q11EdgeS001G003082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P07LogArgument = N3.frac (2508833677550232093432550609959915069689) (1529280423283305314613950252686219140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1529280423283305314613950252686219140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529280423283305314613950252686219140624 rfl
  have hInt7 : (0 : Int) * 1529280423283305314613950252686219140625 < (2508833677550232093432550609959915069689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508833677550232093432550609959915069688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P07LogPositive.lo = N3.frac (272140486741) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G003082P07LogPositive.hi = N3.frac (136070243371) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G003082P07LogValue.lo = N3.frac (272140486741) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G003082P07LogValue.hi = N3.frac (136070243371) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272140486741 : Int) * 549755813888 = (272140486741 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G003082P07LogPositive.lo = q11EdgeS001G003082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136070243371 : Int) * 274877906944 = (136070243371 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G003082P07LogPositive.hi = q11EdgeS001G003082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P07AtanMagnitude : Rat := ((49999196942057777867 : Rat) / 2985629364062500000)
def q11EdgeS001G003082P07AtanReduced : Rat := ((2985629364062500000 : Rat) / 49999196942057777867)
def q11EdgeS001G003082P07AtanRatio : Rat := ((2985629364062500000 : Rat) / 49999196942057777867)
def q11EdgeS001G003082P07AtanDown : Rat := ((65655738547 : Rat) / 1099511627776)
def q11EdgeS001G003082P07AtanUp : Rat := ((16413934637 : Rat) / 274877906944)
def q11EdgeS001G003082P07AtanIndex : Nat := 0
theorem q11EdgeS001G003082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P07AtanArgument = q11EdgeS001G003082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P07AtanArgument = N3.frac (49999196942057777867) (2985629364062500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2985629364062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2985629364062499999 rfl
  have hInt5 : (0 : Int) * 2985629364062500000 ≤ (49999196942057777867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49999196942057777867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P07AtanMagnitude = N3.frac (49999196942057777867) (2985629364062500000) := rfl
  have hInt8 : (2985629364062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2985629364062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49999196942057777867 : Int) * 2985629364062500000 = (49999196942057777867 : Int) * 2985629364062500000 := rfl
  have hBridge11 : q11EdgeS001G003082P07AtanArgument = q11EdgeS001G003082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P07AtanMagnitude = q11EdgeS001G003082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P07AtanMagnitude = N3.frac (49999196942057777867) (2985629364062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2985629364062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2985629364062499999 rfl
  have hInt5 : (1 : Int) * 2985629364062500000 < (49999196942057777867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47013567577995277866 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2985629364062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2985629364062500000 * (49999196942057777867 : Int) = (2985629364062500000 : Int) * 1 * (49999196942057777867 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P07AtanMagnitude) = N3.frac (2985629364062500000) (49999196942057777867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P07AtanReduced = N3.frac (2985629364062500000) (49999196942057777867) := rfl
  have hInt14 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2985629364062500000 : Int) * 49999196942057777867 = (2985629364062500000 : Int) * 49999196942057777867 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P07AtanMagnitude) = q11EdgeS001G003082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P07AtanIndex_exact : atIdx q11EdgeS001G003082P07AtanReduced = q11EdgeS001G003082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P07AtanReduced = N3.frac (2985629364062500000) (49999196942057777867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (49999196942057777867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49999196942057777866 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2985629364062500000 : Int) * 8 < (1 : Int) * 49999196942057777867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26114162029557777866 rfl
  have hBridge13 : q11EdgeS001G003082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P07AtanIndex]
theorem q11EdgeS001G003082P07AtanRatio_exact : (q11EdgeS001G003082P07AtanReduced - (q11EdgeS001G003082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P07AtanReduced * ((q11EdgeS001G003082P07AtanIndex : Rat) / 4)) = q11EdgeS001G003082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P07AtanReduced = N3.frac (2985629364062500000) (49999196942057777867) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2985629364062500000 : Int) * 1 - (0 : Int) * 49999196942057777867) * (49999196942057777867 : Int) = (2985629364062500000 : Int) * 49999196942057777867 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P07AtanReduced - ((q11EdgeS001G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2985629364062500000) (49999196942057777867) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2985629364062500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 49999196942057777867 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P07AtanReduced * ((q11EdgeS001G003082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P07AtanReduced * ((q11EdgeS001G003082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2985629364062500000 : Int) * 1 * (49999196942057777867 : Int) = (2985629364062500000 : Int) * 49999196942057777867 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P07AtanReduced - ((q11EdgeS001G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P07AtanReduced * ((q11EdgeS001G003082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2985629364062500000) (49999196942057777867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P07AtanRatio = N3.frac (2985629364062500000) (49999196942057777867) := rfl
  have hInt35 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49999196942057777867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2985629364062500000 : Int) * 49999196942057777867 = (2985629364062500000 : Int) * 49999196942057777867 := rfl
  have hBridge38 : ((q11EdgeS001G003082P07AtanReduced - ((q11EdgeS001G003082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P07AtanReduced * ((q11EdgeS001G003082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P07AtanDown_exact : rdn q11EdgeS001G003082P07AtanRatio = q11EdgeS001G003082P07AtanDown := by
  have hBridge1 : q11EdgeS001G003082P07AtanRatio = N3.frac (2985629364062500000) (49999196942057777867) := rfl
  have hInt2 : 0 < (49999196942057777867 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65655738547 : Int) * 49999196942057777867 ≤ (2985629364062500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28475719396444660751 rfl
  have hInt4 : (2985629364062500000 : Int) * 1099511627776 < ((65655738547 : Int)+1) * 49999196942057777867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21523477545613117115 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P07AtanRatio) = N3.frac (65655738547) 1099511627776 := root129_rdn_cert (65655738547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65655738547 : Int) * 1099511627776 = (65655738547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P07AtanRatio) = q11EdgeS001G003082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P07AtanUp_exact : rup q11EdgeS001G003082P07AtanRatio = q11EdgeS001G003082P07AtanUp := by
  have hBridge1 : q11EdgeS001G003082P07AtanRatio = N3.frac (2985629364062500000) (49999196942057777867) := rfl
  have hInt2 : 0 < (49999196942057777867 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65655738548 : Int)-1) * 49999196942057777867 < (2985629364062500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28475719396444660750 rfl
  have hInt4 : (2985629364062500000 : Int) * 1099511627776 ≤ (65655738548 : Int) * 49999196942057777867 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21523477545613117116 rfl
  have hBridge5 : (rup q11EdgeS001G003082P07AtanRatio) = N3.frac (65655738548) 1099511627776 := root129_rup_cert (65655738548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P07AtanUp = N3.frac (16413934637) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65655738548 : Int) * 274877906944 = (16413934637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P07AtanRatio) = q11EdgeS001G003082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P07AtanH0 : Rat := ((1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G003082P07AtanH1 : Rat := ((351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G003082P07AtanH2 : Rat := ((174473587092444411836995863081594927883286304831418551555383297213890097659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G003082P07AtanH3 : Rat := ((144288563618050223538271557417476274275464057738159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G003082P07AtanH4 : Rat := ((13259387931723552726727055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G003082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P07AtanP1 : Rat := ((4310676004152021671209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G003082P07AtanP2 : Rat := ((18581927612772040356360338526189177299521681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G003082P07AtanP3 : Rat := ((80100669471266293976260389450283102724905897711604815501948982329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G003082P07AtanP4 : Rat := ((345288033806300018575457034874773116099300096517907406872477266123818727806311389065761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G003082P07AtanP5 : Rat := ((1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G003082P07AtanP6 : Rat := ((6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G003082P07AtanH6_exact : hsum (-q11EdgeS001G003082P07AtanDown ^ 2) 6 0 = q11EdgeS001G003082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge8 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (-4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P07AtanH5_exact : hsum (-q11EdgeS001G003082P07AtanDown ^ 2) 5 1 = q11EdgeS001G003082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge8 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (-4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4310676004152021671209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH6)) = q11EdgeS001G003082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P07AtanDown ^ 2) 5 0 q11EdgeS001G003082P07AtanH6 q11EdgeS001G003082P07AtanH5 q11EdgeS001G003082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b68e883f68150683 : q11EdgeS001G003082P07AtanH4 = N3.frac (13259387931723552726727055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanH4_exact : hsum (-q11EdgeS001G003082P07AtanDown ^ 2) 4 2 = q11EdgeS001G003082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge8 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (-4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P07AtanH4 = N3.frac (13259387931723552726727055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b68e883f68150683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4310676004152021671209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4310676004152021671209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH5) = N3.frac (-4310676004152021671209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4310676004152021671209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259387931723552726727055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH5)) = N3.frac (13259387931723552726727055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259387931723552726727055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259387931723552726727055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH5)) = q11EdgeS001G003082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P07AtanDown ^ 2) 4 1 q11EdgeS001G003082P07AtanH5 q11EdgeS001G003082P07AtanH4 q11EdgeS001G003082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e41fe5b276355d63 : q11EdgeS001G003082P07AtanH3 = N3.frac (144288563618050223538271557417476274275464057738159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanH3_exact : hsum (-q11EdgeS001G003082P07AtanDown ^ 2) 3 3 = q11EdgeS001G003082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge8 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (-4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P07AtanH3 = N3.frac (144288563618050223538271557417476274275464057738159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e41fe5b276355d63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P07AtanH4 = N3.frac (13259387931723552726727055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b68e883f68150683
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4310676004152021671209 : Int) * (13259387931723552726727055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-57156925387023623413320145919392095781894859495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH4) = N3.frac (-57156925387023623413320145919392095781894859495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-57156925387023623413320145919392095781894859495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144288563618050223538271557417476274275464057738159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH4)) = N3.frac (144288563618050223538271557417476274275464057738159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144288563618050223538271557417476274275464057738159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144288563618050223538271557417476274275464057738159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH4)) = q11EdgeS001G003082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P07AtanDown ^ 2) 3 2 q11EdgeS001G003082P07AtanH4 q11EdgeS001G003082P07AtanH3 q11EdgeS001G003082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_73e1a2d1fceb665f : q11EdgeS001G003082P07AtanH2 = N3.frac (174473587092444411836995863081594927883286304831418551555383297213890097659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanH2_exact : hsum (-q11EdgeS001G003082P07AtanDown ^ 2) 2 4 = q11EdgeS001G003082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge8 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (-4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P07AtanH2 = N3.frac (174473587092444411836995863081594927883286304831418551555383297213890097659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_73e1a2d1fceb665f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P07AtanH3 = N3.frac (144288563618050223538271557417476274275464057738159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e41fe5b276355d63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4310676004152021671209 : Int) * (144288563618050223538271557417476274275464057738159 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-88854464123127358350117898390801036726920191853545059731143342815852033 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH3) = N3.frac (-88854464123127358350117898390801036726920191853545059731143342815852033) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-88854464123127358350117898390801036726920191853545059731143342815852033 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174473587092444411836995863081594927883286304831418551555383297213890097659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH3)) = N3.frac (174473587092444411836995863081594927883286304831418551555383297213890097659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174473587092444411836995863081594927883286304831418551555383297213890097659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174473587092444411836995863081594927883286304831418551555383297213890097659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH3)) = q11EdgeS001G003082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P07AtanDown ^ 2) 2 3 q11EdgeS001G003082P07AtanH3 q11EdgeS001G003082P07AtanH2 q11EdgeS001G003082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c909f01891adfbe : q11EdgeS001G003082P07AtanH1 = N3.frac (351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanH1_exact : hsum (-q11EdgeS001G003082P07AtanDown ^ 2) 1 5 = q11EdgeS001G003082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge8 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (-4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P07AtanH1 = N3.frac (351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c909f01891adfbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P07AtanH2 = N3.frac (174473587092444411836995863081594927883286304831418551555383297213890097659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_73e1a2d1fceb665f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4310676004152021671209 : Int) * (174473587092444411836995863081594927883286304831418551555383297213890097659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-752099105237728022101254037097493922474276192564620232429722115539931594634888200810177398599731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH2) = N3.frac (-752099105237728022101254037097493922474276192564620232429722115539931594634888200810177398599731) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-752099105237728022101254037097493922474276192564620232429722115539931594634888200810177398599731 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH2)) = N3.frac (351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH2)) = q11EdgeS001G003082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P07AtanDown ^ 2) 1 4 q11EdgeS001G003082P07AtanH2 q11EdgeS001G003082P07AtanH1 q11EdgeS001G003082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a5ea16c53f84346f : q11EdgeS001G003082P07AtanH0 = N3.frac (1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanH0_exact : hsum (-q11EdgeS001G003082P07AtanDown ^ 2) 0 6 = q11EdgeS001G003082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge8 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (-4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P07AtanH0 = N3.frac (1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5ea16c53f84346f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P07AtanH1 = N3.frac (351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c909f01891adfbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4310676004152021671209 : Int) * (351685761821712435573077327480878604986971969996283086808832143175126323159170802552978566945935309 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1516003374486778979465807476766310128324965351205357512049155615223849296018026918308891193178932467350504208823781818581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH1) = N3.frac (-1516003374486778979465807476766310128324965351205357512049155615223849296018026918308891193178932467350504208823781818581) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1516003374486778979465807476766310128324965351205357512049155615223849296018026918308891193178932467350504208823781818581 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH1)) = N3.frac (1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P07AtanDown ^ 2)) * q11EdgeS001G003082P07AtanH1)) = q11EdgeS001G003082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P07AtanDown ^ 2) 0 5 q11EdgeS001G003082P07AtanH1 q11EdgeS001G003082P07AtanH0 q11EdgeS001G003082P07AtanH1_exact hBridge33
theorem q11EdgeS001G003082P07AtanP0_exact : (q11EdgeS001G003082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eae3a21ebe8fcb25 : q11EdgeS001G003082P07AtanP1 = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanP1_exact : (q11EdgeS001G003082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P07AtanP1 = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eae3a21ebe8fcb25
  have hBridge2 : q11EdgeS001G003082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge10 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4310676004152021671209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P07AtanP0 * (q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4310676004152021671209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4310676004152021671209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P07AtanP0 * (q11EdgeS001G003082P07AtanDown ^ 2)) = q11EdgeS001G003082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07AtanDown ^ 2) 0 q11EdgeS001G003082P07AtanP0 q11EdgeS001G003082P07AtanP1 q11EdgeS001G003082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f7d1a7a54d1ccf6c : q11EdgeS001G003082P07AtanP2 = N3.frac (18581927612772040356360338526189177299521681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanP2_exact : (q11EdgeS001G003082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P07AtanP2 = N3.frac (18581927612772040356360338526189177299521681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7d1a7a54d1ccf6c
  have hBridge2 : q11EdgeS001G003082P07AtanP1 = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eae3a21ebe8fcb25
  have hBridge3 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge10 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4310676004152021671209 : Int) * (4310676004152021671209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18581927612772040356360338526189177299521681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P07AtanP1 * (q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (18581927612772040356360338526189177299521681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18581927612772040356360338526189177299521681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18581927612772040356360338526189177299521681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P07AtanP1 * (q11EdgeS001G003082P07AtanDown ^ 2)) = q11EdgeS001G003082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07AtanDown ^ 2) 1 q11EdgeS001G003082P07AtanP1 q11EdgeS001G003082P07AtanP2 q11EdgeS001G003082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a0d455626e754d4 : q11EdgeS001G003082P07AtanP3 = N3.frac (80100669471266293976260389450283102724905897711604815501948982329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanP3_exact : (q11EdgeS001G003082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P07AtanP3 = N3.frac (80100669471266293976260389450283102724905897711604815501948982329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a0d455626e754d4
  have hBridge2 : q11EdgeS001G003082P07AtanP2 = N3.frac (18581927612772040356360338526189177299521681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7d1a7a54d1ccf6c
  have hBridge3 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge10 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18581927612772040356360338526189177299521681 : Int) * (4310676004152021671209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (80100669471266293976260389450283102724905897711604815501948982329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P07AtanP2 * (q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (80100669471266293976260389450283102724905897711604815501948982329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80100669471266293976260389450283102724905897711604815501948982329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (80100669471266293976260389450283102724905897711604815501948982329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P07AtanP2 * (q11EdgeS001G003082P07AtanDown ^ 2)) = q11EdgeS001G003082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07AtanDown ^ 2) 2 q11EdgeS001G003082P07AtanP2 q11EdgeS001G003082P07AtanP3 q11EdgeS001G003082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f9431a87acdb480 : q11EdgeS001G003082P07AtanP4 = N3.frac (345288033806300018575457034874773116099300096517907406872477266123818727806311389065761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanP4_exact : (q11EdgeS001G003082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P07AtanP4 = N3.frac (345288033806300018575457034874773116099300096517907406872477266123818727806311389065761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f9431a87acdb480
  have hBridge2 : q11EdgeS001G003082P07AtanP3 = N3.frac (80100669471266293976260389450283102724905897711604815501948982329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a0d455626e754d4
  have hBridge3 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge10 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80100669471266293976260389450283102724905897711604815501948982329 : Int) * (4310676004152021671209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (345288033806300018575457034874773116099300096517907406872477266123818727806311389065761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P07AtanP3 * (q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (345288033806300018575457034874773116099300096517907406872477266123818727806311389065761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (345288033806300018575457034874773116099300096517907406872477266123818727806311389065761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (345288033806300018575457034874773116099300096517907406872477266123818727806311389065761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P07AtanP3 * (q11EdgeS001G003082P07AtanDown ^ 2)) = q11EdgeS001G003082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07AtanDown ^ 2) 3 q11EdgeS001G003082P07AtanP3 q11EdgeS001G003082P07AtanP4 q11EdgeS001G003082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_38d371cb602e3e1f : q11EdgeS001G003082P07AtanP5 = N3.frac (1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanP5_exact : (q11EdgeS001G003082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P07AtanP5 = N3.frac (1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38d371cb602e3e1f
  have hBridge2 : q11EdgeS001G003082P07AtanP4 = N3.frac (345288033806300018575457034874773116099300096517907406872477266123818727806311389065761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7f9431a87acdb480
  have hBridge3 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge10 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (345288033806300018575457034874773116099300096517907406872477266123818727806311389065761 : Int) * (4310676004152021671209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P07AtanP4 * (q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P07AtanP4 * (q11EdgeS001G003082P07AtanDown ^ 2)) = q11EdgeS001G003082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07AtanDown ^ 2) 4 q11EdgeS001G003082P07AtanP4 q11EdgeS001G003082P07AtanP5 q11EdgeS001G003082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9c5d601ff2fea64 : q11EdgeS001G003082P07AtanP6 = N3.frac (6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanP6_exact : (q11EdgeS001G003082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P07AtanP6 = N3.frac (6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9c5d601ff2fea64
  have hBridge2 : q11EdgeS001G003082P07AtanP5 = N3.frac (1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_38d371cb602e3e1f
  have hBridge3 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65655738547 : Int) * (65655738547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4310676004152021671209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P07AtanDown ^ 2) = (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanDown) := pow_two q11EdgeS001G003082P07AtanDown
  have hBridge10 : (q11EdgeS001G003082P07AtanDown ^ 2) = N3.frac (4310676004152021671209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1488424841849649538045680321784364338426197812398747598966919724703741008742476429119771656522671196421375049 : Int) * (4310676004152021671209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P07AtanP5 * (q11EdgeS001G003082P07AtanDown ^ 2)) = N3.frac (6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P07AtanP5 * (q11EdgeS001G003082P07AtanDown ^ 2)) = q11EdgeS001G003082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P07AtanDown ^ 2) 5 q11EdgeS001G003082P07AtanP5 q11EdgeS001G003082P07AtanP6 q11EdgeS001G003082P07AtanP5_exact hBridge19
def q11EdgeS001G003082P07AtanSeries : QI := ⟨((1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Rat) / (6435 * 2 ^ 520)), ((1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G003082P07AtanShifted : QI := ⟨((1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Rat) / (6435 * 2 ^ 520)), ((1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G003082P07AtanPositive : QI := ⟨((636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151 : Rat) / (122737884521484375 * 2 ^ 520)), ((636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G003082P07AtanValue : QI := ⟨((830765478745 : Rat) / 549755813888), ((415382739373 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_301daaf20f2ca48b : q11EdgeS001G003082P07AtanSeries.lo = N3.frac (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_301935c74f5a26ff : q11EdgeS001G003082P07AtanSeries.hi = N3.frac (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanSeries_exact : atser q11EdgeS001G003082P07AtanRatio = q11EdgeS001G003082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P07AtanRatio q11EdgeS001G003082P07AtanDown q11EdgeS001G003082P07AtanUp q11EdgeS001G003082P07AtanH0 q11EdgeS001G003082P07AtanP6 q11EdgeS001G003082P07AtanSeries
    q11EdgeS001G003082P07AtanDown_exact q11EdgeS001G003082P07AtanUp_exact q11EdgeS001G003082P07AtanH0_exact q11EdgeS001G003082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P07AtanDown = N3.frac (65655738547) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P07AtanUp = N3.frac (16413934637) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G003082P07AtanH0 = N3.frac (1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5ea16c53f84346f
  have hBridge7 : q11EdgeS001G003082P07AtanP6 = N3.frac (6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9c5d601ff2fea64
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65655738547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65655738547 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (65655738547 : Int) * (1276697686278532972900214182664724567664879402099260281339127225872396723602318364423365558680489294093421565917686227402539 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (83822529493863190287455098697336455974372932338514715973703400183047493269093238537637155538530791403030277724542933069523887507970833 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanH0) = N3.frac (83822529493863190287455098697336455974372932338514715973703400183047493269093238537637155538530791403030277724542933069523887507970833) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65655738547 : Int) * (6416117249745052071390174464455516966348169990517867202867793518168229633873356269105545267991687128444638897285409131118754264241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (421254916636157841206094073463007166654278046269352558203554059835634579203446614113777053663135257874586418203997209950659371581348447397827 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanP6) = N3.frac (421254916636157841206094073463007166654278046269352558203554059835634579203446614113777053663135257874586418203997209950659371581348447397827) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (421254916636157841206094073463007166654278046269352558203554059835634579203446614113777053663135257874586418203997209950659371581348447397827 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (421254916636157841206094073463007166654278046269352558203554059835634579203446614113777053663135257874586418203997209950659371581348447397827 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanP6) / (13 : Rat)) = N3.frac (421254916636157841206094073463007166654278046269352558203554059835634579203446614113777053663135257874586418203997209950659371581348447397827) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((83822529493863190287455098697336455974372932338514715973703400183047493269093238537637155538530791403030277724542933069523887507970833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (421254916636157841206094073463007166654278046269352558203554059835634579203446614113777053663135257874586418203997209950659371581348447397827 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanH0) - ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanP6) / (13 : Rat))) = N3.frac (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((83822529493863190287455098697336455974372932338514715973703400183047493269093238537637155538530791403030277724542933069523887507970833 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (421254916636157841206094073463007166654278046269352558203554059835634579203446614113777053663135257874586418203997209950659371581348447397827 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1317357862217020012439736223879516270867719045565547947313829440938380670428592243802718479297492421309631650552627601803335070843959097763435603507721250464269 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanH0) + ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanP6) / (13 : Rat))) = N3.frac (1317357862217020012439736223879516270867719045565547947313829440938380670428592243802718479297492421309631650552627601803335070843959097763435603507721250464269) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16413934637 : Int) * 1099511627776 - (65655738547 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G003082P07AtanUp - q11EdgeS001G003082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1317357862217020012439736223879516270867719045565547947313829440938380670428592243802718479297492421309631650552627601803335070843959097763435603507721250464269 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanH0) + ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P07AtanUp - q11EdgeS001G003082P07AtanDown)) = N3.frac (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P07AtanSeries.lo = N3.frac (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_301daaf20f2ca48b
  have hBridge52 : q11EdgeS001G003082P07AtanSeries.hi = N3.frac (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_301935c74f5a26ff
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanH0) - ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanP6) / (13 : Rat))) = q11EdgeS001G003082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanH0) + ((q11EdgeS001G003082P07AtanDown * q11EdgeS001G003082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P07AtanUp - q11EdgeS001G003082P07AtanDown)) = q11EdgeS001G003082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ce7f180ae6c8b7d : q11EdgeS001G003082P07AtanShifted.lo = N3.frac (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b46a38ae8e43641d : q11EdgeS001G003082P07AtanShifted.hi = N3.frac (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanShifted_exact : atanS q11EdgeS001G003082P07AtanReduced = q11EdgeS001G003082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P07AtanReduced q11EdgeS001G003082P07AtanRatio q11EdgeS001G003082P07AtanIndex q11EdgeS001G003082P07AtanSeries q11EdgeS001G003082P07AtanShifted
    q11EdgeS001G003082P07AtanIndex_exact q11EdgeS001G003082P07AtanRatio_exact q11EdgeS001G003082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P07AtanSeries.lo = N3.frac (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_301daaf20f2ca48b
  have hBridge5 : q11EdgeS001G003082P07AtanSeries.hi = N3.frac (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_301935c74f5a26ff
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P07AtanSeries.lo) = N3.frac (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P07AtanSeries.hi) = N3.frac (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P07AtanShifted.lo = N3.frac (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ce7f180ae6c8b7d
  have hBridge17 : q11EdgeS001G003082P07AtanShifted.hi = N3.frac (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b46a38ae8e43641d
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P07AtanSeries.lo) = q11EdgeS001G003082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P07AtanSeries.hi) = q11EdgeS001G003082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_23cec846fa42dbf0 : q11EdgeS001G003082P07AtanPositive.lo = N3.frac (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6d07881c6c7f368 : q11EdgeS001G003082P07AtanPositive.hi = N3.frac (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P07AtanPositive_exact : atanP q11EdgeS001G003082P07AtanMagnitude = q11EdgeS001G003082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P07AtanMagnitude q11EdgeS001G003082P07AtanReduced q11EdgeS001G003082P07AtanShifted q11EdgeS001G003082P07AtanPositive
    q11EdgeS001G003082P07AtanReduced_exact q11EdgeS001G003082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P07AtanMagnitude = N3.frac (49999196942057777867) (2985629364062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2985629364062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2985629364062499999 rfl
  have hInt7 : (1 : Int) * 2985629364062500000 < (49999196942057777867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47013567577995277866 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P07AtanShifted.lo = N3.frac (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ce7f180ae6c8b7d
  have hBridge24 : q11EdgeS001G003082P07AtanShifted.hi = N3.frac (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b46a38ae8e43641d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1317357862237108464361019633888456849041438070743040176361878530294159345463781510942023671062966591082845221387041088105101322462291305486931823623667227746829 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P07AtanShifted.hi) = N3.frac (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1317357862217019595397368754083253476834586317188452959578563634279348048910073006524485067885344448670348524048722305962781048886721246610657737972758326615539 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P07AtanShifted.lo) = N3.frac (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P07AtanPositive.lo = N3.frac (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23cec846fa42dbf0
  have hBridge46 : q11EdgeS001G003082P07AtanPositive.hi = N3.frac (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6d07881c6c7f368
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P07AtanShifted.hi) = q11EdgeS001G003082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P07AtanShifted.lo) = q11EdgeS001G003082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P07AtanValue_exact : atanI q11EdgeS001G003082P07AtanArgument = q11EdgeS001G003082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P07AtanArgument q11EdgeS001G003082P07AtanMagnitude q11EdgeS001G003082P07AtanPositive q11EdgeS001G003082P07AtanValue
    q11EdgeS001G003082P07AtanMagnitude_exact q11EdgeS001G003082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P07AtanArgument = N3.frac (49999196942057777867) (2985629364062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2985629364062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2985629364062499999 rfl
  have hInt7 : (0 : Int) * 2985629364062500000 ≤ (49999196942057777867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49999196942057777867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P07AtanPositive.lo = N3.frac (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23cec846fa42dbf0
  have hBridge10 : q11EdgeS001G003082P07AtanPositive.hi = N3.frac (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6d07881c6c7f368
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1661530957490 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 387076273711761363983656748807773560917142610484143856903315990486951132730189533219482726684195201159810183824280922295644816888945211700488194650307093348587535535676850176 rfl
  have hInt13 : (636626906495672446762919338994998066985109337201291648290100758954924301780747840402502469211885737438597052016301728511557703947511403978422627265649007640495805554881906151 : Int) * 1099511627776 < ((1661530957490 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34209097524472094687040765173938449973139220841598581503183608587021286867092081993994134198148663865508932422936058843241444028510238385475186850445597851412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P07AtanPositive.lo) = N3.frac (1661530957490) 1099511627776 := root129_rdn_cert (1661530957490 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1661530957492 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 387085022040152425596215357000362460488701148620145503071178476035276656475981071847254133488616219505273186911155689646434113905876889689642316882326846563696921888300204031 rfl
  have hInt17 : (636626906496055611532551455544729408461485357302072309494746620321308173285099302486646795024044931128916463781542587205548745664756134111096773643839131058133149623030200857 : Int) * 1099511627776 ≤ (1661530957492 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34200349196081033074482156981349550401580682705596935335321123038695763121300543366222727393727645520045929336061291492452147011578560396321064618425844636303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G003082P07AtanPositive.hi) = N3.frac (1661530957492) 1099511627776 := root129_rup_cert (1661530957492 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P07AtanValue.lo = N3.frac (830765478745) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G003082P07AtanValue.hi = N3.frac (415382739373) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661530957490 : Int) * 549755813888 = (830765478745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P07AtanPositive.lo) = q11EdgeS001G003082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661530957492 : Int) * 274877906944 = (415382739373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P07AtanPositive.hi) = q11EdgeS001G003082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P07 : EV := ⟨⟨((-465493311463 : Rat) / 549755813888), ((-232746655731 : Rat) / 274877906944)⟩, ⟨((272140486741 : Rat) / 1099511627776), ((136070243371 : Rat) / 549755813888)⟩, ⟨((830765478745 : Rat) / 549755813888), ((415382739373 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G003082P07AtU_exact : edge q11EdgeS001G003082P07U q11EdgeS001G003082Y = q11EdgeS001G003082P07 := by
  refine q11Edge082_exact q11EdgeS001G003082P07U q11EdgeS001G003082Y q11EdgeS001G003082P07LogArgument q11EdgeS001G003082P07AtanArgument q11EdgeS001G003082P07LogValue q11EdgeS001G003082P07AtanValue q11EdgeS001G003082P07
    q11EdgeS001G003082P07LogArgument_exact q11EdgeS001G003082P07AtanArgument_exact q11EdgeS001G003082P07LogValue_exact q11EdgeS001G003082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P07U = N3.frac (49999196942057777867) (39106015180318555625) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (39106015180318555625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39106015180318555624 rfl
  have hInt18 : (0 : Int) * 39106015180318555625 ≤ (49999196942057777867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49999196942057777867 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P07LogValue.lo = N3.frac (272140486741) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G003082P07LogValue.hi = N3.frac (136070243371) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272140486741 : Int) * (1099511627776 : Int) = (272140486741 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.lo) = N3.frac (272140486741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (136070243371 : Int) * (549755813888 : Int) = (136070243371 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.hi) = N3.frac (136070243371) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P07AtanValue.lo = N3.frac (830765478745) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G003082P07AtanValue.hi = N3.frac (415382739373) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272140486741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827371141035 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.lo) - (1 : Rat)) = N3.frac (-827371141035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39106015180318555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8599503681349004250692190208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49999196942057777867 : Int) * (-827371141035 : Int) * (8599503681349004250692190208000 : Int) = (-8273578524956805290943271694469 : Int) * 39106015180318555625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.lo) - (1 : Rat))) = N3.frac (-8273578524956805290943271694469) (8599503681349004250692190208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (830765478745 : Int) * (1074937960168625531336523776 : Int) = (124017890399525635530078125 : Int) * 62569624288509689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P07AtanValue.lo) = N3.frac (124017890399525635530078125) (1074937960168625531336523776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8599503681349004250692190208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8599503681349004250692190208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8273578524956805290943271694469 : Int) * 1074937960168625531336523776 + (124017890399525635530078125 : Int) * 8599503681349004250692190208000) * (8599503681349004250692190208000 : Int) = (-7281435401760600206702646694469 : Int) * 8599503681349004250692190208000 * 1074937960168625531336523776 := rfl
  have hBridge57 : ((q11EdgeS001G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P07AtanValue.lo)) = N3.frac (-7281435401760600206702646694469) (8599503681349004250692190208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((136070243371 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413685570517 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.hi) - (1 : Rat)) = N3.frac (-413685570517) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39106015180318555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21498759203372510626730475520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49999196942057777867 : Int) * (-413685570517 : Int) * (21498759203372510626730475520000 : Int) = (-20683946312367013628887150347239 : Int) * 39106015180318555625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.hi) - (1 : Rat))) = N3.frac (-20683946312367013628887150347239) (21498759203372510626730475520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537468980084312765668261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (415382739373 : Int) * (537468980084312765668261888 : Int) = (62008945199837458499140625 : Int) * 62569624288509689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P07AtanValue.hi) = N3.frac (62008945199837458499140625) (537468980084312765668261888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21498759203372510626730475520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537468980084312765668261888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21498759203372510626730475520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20683946312367013628887150347239 : Int) * 537468980084312765668261888 + (62008945199837458499140625 : Int) * 21498759203372510626730475520000) * (21498759203372510626730475520000 : Int) = (-18203588504373515288921525347239 : Int) * 21498759203372510626730475520000 * 537468980084312765668261888 := rfl
  have hBridge77 : ((q11EdgeS001G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P07AtanValue.hi)) = N3.frac (-18203588504373515288921525347239) (21498759203372510626730475520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8599503681349004250692190208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-930986622926 : Int) * 8599503681349004250692190208000 ≤ (-7281435401760600206702646694469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3224209810352127025329582637056 rfl
  have hInt80 : (-7281435401760600206702646694469 : Int) * 1099511627776 < ((-930986622926 : Int)+1) * 8599503681349004250692190208000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5375293870996877225362607570943 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P07AtanValue.lo))) = N3.frac (-930986622926) 1099511627776 := root129_rdn_cert (-930986622926 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21498759203372510626730475520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-930986622924 : Int)-1) * 21498759203372510626730475520000 < (-18203588504373515288921525347239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17331848733151364476586778689535 rfl
  have hInt84 : (-18203588504373515288921525347239 : Int) * 1099511627776 ≤ (-930986622924 : Int) * 21498759203372510626730475520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4166910470221146150143696830464 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P07AtanValue.hi))) = N3.frac (-930986622924) 1099511627776 := root129_rup_cert (-930986622924 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P07.g.lo = N3.frac (-465493311463) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-930986622926 : Int) * 549755813888 = (-465493311463 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P07AtanValue.lo))) = q11EdgeS001G003082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P07.g.hi = N3.frac (-232746655731) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-930986622924 : Int) * 274877906944 = (-232746655731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P07AtanValue.hi))) = q11EdgeS001G003082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P07.l.lo = N3.frac (272140486741) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272140486741 : Int) * 1099511627776 = (272140486741 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.lo) = q11EdgeS001G003082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P07.l.hi = N3.frac (136070243371) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (136070243371 : Int) * 549755813888 = (136070243371 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P07LogValue.hi) = q11EdgeS001G003082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P07.a.lo = N3.frac (830765478745) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830765478745 : Int) * 549755813888 = (830765478745 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G003082P07AtanValue.lo = q11EdgeS001G003082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P07.a.hi = N3.frac (415382739373) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (415382739373 : Int) * 274877906944 = (415382739373 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G003082P07AtanValue.hi = q11EdgeS001G003082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P07_exact : edge (q11EdgeS001G003082X - pinnedEdge 7) q11EdgeS001G003082Y = q11EdgeS001G003082P07 := by
  rw [q11EdgeS001G003082P07U_exact]
  exact q11EdgeS001G003082P07AtU_exact

end Li2Lean.P0.Q11Data
end
