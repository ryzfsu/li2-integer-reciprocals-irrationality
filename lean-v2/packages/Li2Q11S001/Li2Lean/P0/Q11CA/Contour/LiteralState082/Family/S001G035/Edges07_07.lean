/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G035.Coordinates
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
def q11EdgeS001G035082P07U : Rat := ((798196425602935751963 : Rat) / 627100513172101825625)
def q11EdgeS001G035082P07LogArgument : Rat := ((644002097048939938656677248045188258353369 : Rat) / 393255053620713455304967129633457906640625)
def q11EdgeS001G035082P07AtanArgument : Rat := ((798196425602935751963 : Rat) / 82973268006250000000)
theorem q11EdgeS001G035082P07U_exact : q11EdgeS001G035082X - pinnedEdge 7 = q11EdgeS001G035082P07U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627100513172101825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (36 : Int) * 5016804105376814605000) * (627100513172101825625 : Int) = (798196425602935751963 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 7) = N3.frac (798196425602935751963) (627100513172101825625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P07U = N3.frac (798196425602935751963) (627100513172101825625) := rfl
  have hInt9 : (627100513172101825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627100513172101825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (798196425602935751963 : Int) * 627100513172101825625 = (798196425602935751963 : Int) * 627100513172101825625 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 7) = q11EdgeS001G035082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P07LogArgument_exact : q11EdgeS001G035082P07U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P07LogArgument := by
  have hBridge1 : q11EdgeS001G035082P07U = N3.frac (798196425602935751963) (627100513172101825625) := rfl
  have hInt2 : (627100513172101825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627100513172101825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (798196425602935751963 : Int) * (798196425602935751963 : Int) * (393255053620713455304967129633457906640625 : Int) = (637117533845302948806638185545188258353369 : Int) * 627100513172101825625 * 627100513172101825625 := rfl
  have hBridge6 : (q11EdgeS001G035082P07U * q11EdgeS001G035082P07U) = N3.frac (637117533845302948806638185545188258353369) (393255053620713455304967129633457906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07U ^ 2) = (q11EdgeS001G035082P07U * q11EdgeS001G035082P07U) := pow_two q11EdgeS001G035082P07U
  have hBridge8 : (q11EdgeS001G035082P07U ^ 2) = N3.frac (637117533845302948806638185545188258353369) (393255053620713455304967129633457906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((637117533845302948806638185545188258353369 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 393255053620713455304967129633457906640625) * (393255053620713455304967129633457906640625 : Int) = (644002097048939938656677248045188258353369 : Int) * 393255053620713455304967129633457906640625 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P07U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (644002097048939938656677248045188258353369) (393255053620713455304967129633457906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P07LogArgument = N3.frac (644002097048939938656677248045188258353369) (393255053620713455304967129633457906640625) := rfl
  have hInt23 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (644002097048939938656677248045188258353369 : Int) * 393255053620713455304967129633457906640625 = (644002097048939938656677248045188258353369 : Int) * 393255053620713455304967129633457906640625 := rfl
  have hBridge26 : ((q11EdgeS001G035082P07U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P07AtanArgument_exact : q11EdgeS001G035082P07U / q11EdgeS001G035082Y = q11EdgeS001G035082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P07U = N3.frac (798196425602935751963) (627100513172101825625) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (627100513172101825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82973268006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (798196425602935751963 : Int) * 1003360821075362921 * (82973268006250000000 : Int) = (798196425602935751963 : Int) * 627100513172101825625 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P07U / q11EdgeS001G035082Y) = N3.frac (798196425602935751963) (82973268006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P07AtanArgument = N3.frac (798196425602935751963) (82973268006250000000) := rfl
  have hInt10 : (82973268006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82973268006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798196425602935751963 : Int) * 82973268006250000000 = (798196425602935751963 : Int) * 82973268006250000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P07U / q11EdgeS001G035082Y) = q11EdgeS001G035082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P07LogK : Int := 1
def q11EdgeS001G035082P07LogDown : Rat := ((450145387515 : Rat) / 549755813888)
def q11EdgeS001G035082P07LogUp : Rat := ((900290775031 : Rat) / 1099511627776)
def q11EdgeS001G035082P07LogY : Rat := ((-99610426373 : Rat) / 999901201403)
theorem q11EdgeS001G035082P07LogK_exact : logRed q11EdgeS001G035082P07LogArgument = q11EdgeS001G035082P07LogK := by
  have hBridge1 : q11EdgeS001G035082P07LogArgument = N3.frac (644002097048939938656677248045188258353369) (393255053620713455304967129633457906640625) := rfl
  have hInt2 : (393255053620713455304967129633457906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-127830636563146070056554222565646566663896 : Int) * 644002097048939938656677248045188258353369 + (209337927779476229812599114037241722435753 : Int) * 393255053620713455304967129633457906640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P07LogArgument.num = (644002097048939938656677248045188258353369 : Int) ∧ q11EdgeS001G035082P07LogArgument.den = (393255053620713455304967129633457906640625 : Nat) := N3.canonical hInt2 (-127830636563146070056554222565646566663896) (209337927779476229812599114037241722435753) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 644002097048939938656677248045188258353369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (644002097048939938656677248045188258353369 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 644002097048939938656677248045188258353369 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393255053620713455304967129633457906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393255053620713455304967129633457906640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393255053620713455304967129633457906640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (644002097048939938656677248045188258353369 : Int) * 1 * (393255053620713455304967129633457906640625 : Int) = (644002097048939938656677248045188258353369 : Int) * 393255053620713455304967129633457906640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P07LogArgument / pow2z (0 : Int)) = N3.frac (644002097048939938656677248045188258353369) (393255053620713455304967129633457906640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (393255053620713455304967129633457906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393255053620713455304967129633457906640624 rfl
  have hInt41 : (4 : Int) * 393255053620713455304967129633457906640625 < (644002097048939938656677248045188258353369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358986076663965994750163225601733148497606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G035082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 644002097048939938656677248045188258353369 : Int) - (Nat.log2 393255053620713455304967129633457906640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G035082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G035082P07LogDown_exact : rdn (q11EdgeS001G035082P07LogArgument / pow2z q11EdgeS001G035082P07LogK) = q11EdgeS001G035082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogArgument = N3.frac (644002097048939938656677248045188258353369) (393255053620713455304967129633457906640625) := rfl
  have hInt10 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (786510107241426910609934259266915813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644002097048939938656677248045188258353369 : Int) * 1 * (786510107241426910609934259266915813281250 : Int) = (644002097048939938656677248045188258353369 : Int) * 393255053620713455304967129633457906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P07LogArgument / pow2z q11EdgeS001G035082P07LogK) = N3.frac (644002097048939938656677248045188258353369) (786510107241426910609934259266915813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (786510107241426910609934259266915813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900290775030 : Int) * 786510107241426910609934259266915813281250 ≤ (644002097048939938656677248045188258353369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124829211544543516868458769735848736389844 rfl
  have hInt18 : (644002097048939938656677248045188258353369 : Int) * 1099511627776 < ((900290775030 : Int)+1) * 786510107241426910609934259266915813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661680895696883393741475489531067076891405 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P07LogArgument / pow2z q11EdgeS001G035082P07LogK)) = N3.frac (900290775030) 1099511627776 := root129_rdn_cert (900290775030 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P07LogDown = N3.frac (450145387515) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900290775030 : Int) * 549755813888 = (450145387515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P07LogArgument / pow2z q11EdgeS001G035082P07LogK)) = q11EdgeS001G035082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P07LogUp_exact : rup (q11EdgeS001G035082P07LogArgument / pow2z q11EdgeS001G035082P07LogK) = q11EdgeS001G035082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G035082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogArgument = N3.frac (644002097048939938656677248045188258353369) (393255053620713455304967129633457906640625) := rfl
  have hInt10 : (393255053620713455304967129633457906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (786510107241426910609934259266915813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (644002097048939938656677248045188258353369 : Int) * 1 * (786510107241426910609934259266915813281250 : Int) = (644002097048939938656677248045188258353369 : Int) * 393255053620713455304967129633457906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P07LogArgument / pow2z q11EdgeS001G035082P07LogK) = N3.frac (644002097048939938656677248045188258353369) (786510107241426910609934259266915813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (786510107241426910609934259266915813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900290775031 : Int)-1) * 786510107241426910609934259266915813281250 < (644002097048939938656677248045188258353369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124829211544543516868458769735848736389843 rfl
  have hInt18 : (644002097048939938656677248045188258353369 : Int) * 1099511627776 ≤ (900290775031 : Int) * 786510107241426910609934259266915813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661680895696883393741475489531067076891406 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P07LogArgument / pow2z q11EdgeS001G035082P07LogK)) = N3.frac (900290775031) 1099511627776 := root129_rup_cert (900290775031 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P07LogUp = N3.frac (900290775031) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900290775031 : Int) * 1099511627776 = (900290775031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P07LogArgument / pow2z q11EdgeS001G035082P07LogK)) = q11EdgeS001G035082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P07LogY_exact : logCoordinate q11EdgeS001G035082P07LogDown = q11EdgeS001G035082P07LogY := by
  have hBridge1 : q11EdgeS001G035082P07LogDown = N3.frac (450145387515) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450145387515 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99610426373 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P07LogDown - (1 : Rat)) = N3.frac (-99610426373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450145387515 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999901201403 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P07LogDown + (1 : Rat)) = N3.frac (999901201403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99610426373 : Int) * 549755813888 * (999901201403 : Int) = (-99610426373 : Int) * 549755813888 * (999901201403 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P07LogDown - (1 : Rat)) / (q11EdgeS001G035082P07LogDown + (1 : Rat))) = N3.frac (-99610426373) (999901201403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P07LogDown = ((q11EdgeS001G035082P07LogDown - (1 : Rat)) / (q11EdgeS001G035082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P07LogDown = N3.frac (-99610426373) (999901201403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt23 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99610426373 : Int) * 999901201403 = (-99610426373 : Int) * 999901201403 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P07LogDown = q11EdgeS001G035082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P07LogH0 : Rat := ((3473097952210923075315439224687590318045060987722529123393842736087863267509774985613845562566019272527074218757415467430412 : Rat) / 3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785)
def q11EdgeS001G035082P07LogH1 : Rat := ((1161008544704670122841007282061920321599641519179664140710967096054753268796163137163031558635442563 : Rat) / 3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865)
def q11EdgeS001G035082P07LogH2 : Rat := ((697537067283468683981095590423681619637071236058104018097629143588363117152 : Rat) / 3462946484437977708888777721039182279966527099873583606635078964778390283985)
def q11EdgeS001G035082P07LogH3 : Rat := ((99730945246006528374244612376284252998276275836799 : Rat) / 692726170873357573406007739094305235456280688757733)
def q11EdgeS001G035082P07LogH4 : Rat := ((11087126671618688146268660 : Rat) / 98980438844149114147672491)
def q11EdgeS001G035082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P07LogP1 : Rat := ((9922237042210853935129 : Rat) / 999802412567162769168409)
def q11EdgeS001G035082P07LogP2 : Rat := ((98450787921821195215221317078795384540246641 : Rat) / 999604864175119153544022711535793990557403591281)
def q11EdgeS001G035082P07LogP3 : Rat := ((976852054752739199315048737566698318008579622939589696731074151689 : Rat) / 999407354816155182940484190776098782097121818145334374209257998493041929)
def q11EdgeS001G035082P07LogP4 : Rat := ((9692557642427414134192662039187061684328186360993684277467345786537733356476721111782881 : Rat) / 999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961)
def q11EdgeS001G035082P07LogP5 : Rat := ((96171854473457193238931273207751396273778611156014174948846689189227129805242751536692766504980494347906726649 : Rat) / 999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049)
def q11EdgeS001G035082P07LogP6 : Rat := ((954239936874648582521057806989733097713143497569388775354913003195278951400593597932976907525789620158116459528320208355790981552721 : Rat) / 998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041)
theorem q11EdgeS001G035082P07LogH6_exact : hsum (q11EdgeS001G035082P07LogY ^ 2) 6 0 = q11EdgeS001G035082P07LogH6 := by
  have hBridge1 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt2 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge6 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge8 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P07LogH5_exact : hsum (q11EdgeS001G035082P07LogY ^ 2) 5 1 = q11EdgeS001G035082P07LogH5 := by
  have hBridge1 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt2 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge6 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge8 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9922237042210853935129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 999802412567162769168409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH6)) = q11EdgeS001G035082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 5 0 q11EdgeS001G035082P07LogH6 q11EdgeS001G035082P07LogH5 q11EdgeS001G035082P07LogH6_exact hBridge32
theorem q11EdgeS001G035082P07LogH4_exact : hsum (q11EdgeS001G035082P07LogY ^ 2) 4 2 = q11EdgeS001G035082P07LogH4 := by
  have hBridge1 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt2 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge6 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge8 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogH4 = N3.frac (11087126671618688146268660) (98980438844149114147672491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10997826538238790460852499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9922237042210853935129 : Int) * (1 : Int) * (10997826538238790460852499 : Int) = (9922237042210853935129 : Int) * 999802412567162769168409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH5) = N3.frac (9922237042210853935129) (10997826538238790460852499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10997826538238790460852499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98980438844149114147672491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10997826538238790460852499 + (9922237042210853935129 : Int) * 9) * (98980438844149114147672491 : Int) = (11087126671618688146268660 : Int) * 9 * 10997826538238790460852499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH5)) = N3.frac (11087126671618688146268660) (98980438844149114147672491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98980438844149114147672491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98980438844149114147672491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11087126671618688146268660 : Int) * 98980438844149114147672491 = (11087126671618688146268660 : Int) * 98980438844149114147672491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH5)) = q11EdgeS001G035082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 4 1 q11EdgeS001G035082P07LogH5 q11EdgeS001G035082P07LogH4 q11EdgeS001G035082P07LogH5_exact hBridge32
theorem q11EdgeS001G035082P07LogH3_exact : hsum (q11EdgeS001G035082P07LogY ^ 2) 3 3 = q11EdgeS001G035082P07LogH3 := by
  have hBridge1 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt2 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge6 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge8 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogH3 = N3.frac (99730945246006528374244612376284252998276275836799) (692726170873357573406007739094305235456280688757733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P07LogH4 = N3.frac (11087126671618688146268660) (98980438844149114147672491) := rfl
  have hInt19 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98980438844149114147672491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98960881553336796200858248442043605065182955536819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9922237042210853935129 : Int) * (11087126671618688146268660 : Int) * (98960881553336796200858248442043605065182955536819 : Int) = (110009098952818881912337704891521133299045757140 : Int) * 999802412567162769168409 * 98980438844149114147672491 := rfl
  have hBridge23 : ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH4) = N3.frac (110009098952818881912337704891521133299045757140) (98960881553336796200858248442043605065182955536819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98960881553336796200858248442043605065182955536819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (692726170873357573406007739094305235456280688757733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98960881553336796200858248442043605065182955536819 + (110009098952818881912337704891521133299045757140 : Int) * 7) * (692726170873357573406007739094305235456280688757733 : Int) = (99730945246006528374244612376284252998276275836799 : Int) * 7 * 98960881553336796200858248442043605065182955536819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH4)) = N3.frac (99730945246006528374244612376284252998276275836799) (692726170873357573406007739094305235456280688757733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (692726170873357573406007739094305235456280688757733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (692726170873357573406007739094305235456280688757733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99730945246006528374244612376284252998276275836799 : Int) * 692726170873357573406007739094305235456280688757733 = (99730945246006528374244612376284252998276275836799 : Int) * 692726170873357573406007739094305235456280688757733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH4)) = q11EdgeS001G035082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 3 2 q11EdgeS001G035082P07LogH4 q11EdgeS001G035082P07LogH3 q11EdgeS001G035082P07LogH4_exact hBridge32
theorem q11EdgeS001G035082P07LogH2_exact : hsum (q11EdgeS001G035082P07LogY ^ 2) 2 4 = q11EdgeS001G035082P07LogH2 := by
  have hBridge1 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt2 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge6 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge8 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogH2 = N3.frac (697537067283468683981095590423681619637071236058104018097629143588363117152) (3462946484437977708888777721039182279966527099873583606635078964778390283985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P07LogH3 = N3.frac (99730945246006528374244612376284252998276275836799) (692726170873357573406007739094305235456280688757733) := rfl
  have hInt19 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (692726170873357573406007739094305235456280688757733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (692589296887595541777755544207836455993305419974716721327015792955678056797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9922237042210853935129 : Int) * (99730945246006528374244612376284252998276275836799 : Int) * (692589296887595541777755544207836455993305419974716721327015792955678056797 : Int) = (989554079174628440668009243169032728753163216677459354122670126537012071 : Int) * 999802412567162769168409 * 692726170873357573406007739094305235456280688757733 := rfl
  have hBridge23 : ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH3) = N3.frac (989554079174628440668009243169032728753163216677459354122670126537012071) (692589296887595541777755544207836455993305419974716721327015792955678056797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (692589296887595541777755544207836455993305419974716721327015792955678056797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3462946484437977708888777721039182279966527099873583606635078964778390283985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 692589296887595541777755544207836455993305419974716721327015792955678056797 + (989554079174628440668009243169032728753163216677459354122670126537012071 : Int) * 5) * (3462946484437977708888777721039182279966527099873583606635078964778390283985 : Int) = (697537067283468683981095590423681619637071236058104018097629143588363117152 : Int) * 5 * 692589296887595541777755544207836455993305419974716721327015792955678056797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH3)) = N3.frac (697537067283468683981095590423681619637071236058104018097629143588363117152) (3462946484437977708888777721039182279966527099873583606635078964778390283985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3462946484437977708888777721039182279966527099873583606635078964778390283985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3462946484437977708888777721039182279966527099873583606635078964778390283985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (697537067283468683981095590423681619637071236058104018097629143588363117152 : Int) * 3462946484437977708888777721039182279966527099873583606635078964778390283985 = (697537067283468683981095590423681619637071236058104018097629143588363117152 : Int) * 3462946484437977708888777721039182279966527099873583606635078964778390283985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH3)) = q11EdgeS001G035082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 2 3 q11EdgeS001G035082P07LogH3 q11EdgeS001G035082P07LogH2 q11EdgeS001G035082P07LogH3_exact hBridge32
theorem q11EdgeS001G035082P07LogH1_exact : hsum (q11EdgeS001G035082P07LogY ^ 2) 1 5 = q11EdgeS001G035082P07LogH1 := by
  have hBridge1 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt2 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge6 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge8 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogH1 = N3.frac (1161008544704670122841007282061920321599641519179664140710967096054753268796163137163031558635442563) (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P07LogH2 = N3.frac (697537067283468683981095590423681619637071236058104018097629143588363117152) (3462946484437977708888777721039182279966527099873583606635078964778390283985) := rfl
  have hInt19 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3462946484437977708888777721039182279966527099873583606635078964778390283985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9922237042210853935129 : Int) * (697537067283468683981095590423681619637071236058104018097629143588363117152 : Int) * (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 : Int) = (6921128127315157725979280109190967171463045732660750423588681571197885058583040487367264035232608 : Int) * 999802412567162769168409 * 3462946484437977708888777721039182279966527099873583606635078964778390283985 := rfl
  have hBridge23 : ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH2) = N3.frac (6921128127315157725979280109190967171463045732660750423588681571197885058583040487367264035232608) (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 + (6921128127315157725979280109190967171463045732660750423588681571197885058583040487367264035232608 : Int) * 3) * (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 : Int) = (1161008544704670122841007282061920321599641519179664140710967096054753268796163137163031558635442563 : Int) * 3 * 3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH2)) = N3.frac (1161008544704670122841007282061920321599641519179664140710967096054753268796163137163031558635442563) (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1161008544704670122841007282061920321599641519179664140710967096054753268796163137163031558635442563 : Int) * 3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 = (1161008544704670122841007282061920321599641519179664140710967096054753268796163137163031558635442563 : Int) * 3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH2)) = q11EdgeS001G035082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 1 4 q11EdgeS001G035082P07LogH2 q11EdgeS001G035082P07LogH1 q11EdgeS001G035082P07LogH2_exact hBridge32
theorem q11EdgeS001G035082P07LogH0_exact : hsum (q11EdgeS001G035082P07LogY ^ 2) 0 6 = q11EdgeS001G035082P07LogH0 := by
  have hBridge1 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt2 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge6 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge8 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P07LogH0 = N3.frac (3473097952210923075315439224687590318045060987722529123393842736087863267509774985613845562566019272527074218757415467430412) (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P07LogH1 = N3.frac (1161008544704670122841007282061920321599641519179664140710967096054753268796163137163031558635442563) (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865) := rfl
  have hInt19 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9922237042210853935129 : Int) * (1161008544704670122841007282061920321599641519179664140710967096054753268796163137163031558635442563 : Int) * (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 : Int) = (11519801988591994063613105941211390163261416528377354620476221848139122727830255084604805406155058158023516011939007495627 : Int) * 999802412567162769168409 * 3462262249732064895345084005858188063284535420341010170862135243450666151212740290026992883800629865 := rfl
  have hBridge23 : ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH1) = N3.frac (11519801988591994063613105941211390163261416528377354620476221848139122727830255084604805406155058158023516011939007495627) (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 + (11519801988591994063613105941211390163261416528377354620476221848139122727830255084604805406155058158023516011939007495627 : Int) * 1) * (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 : Int) = (3473097952210923075315439224687590318045060987722529123393842736087863267509774985613845562566019272527074218757415467430412 : Int) * 1 * 3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH1)) = N3.frac (3473097952210923075315439224687590318045060987722529123393842736087863267509774985613845562566019272527074218757415467430412) (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3473097952210923075315439224687590318045060987722529123393842736087863267509774985613845562566019272527074218757415467430412 : Int) * 3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 = (3473097952210923075315439224687590318045060987722529123393842736087863267509774985613845562566019272527074218757415467430412 : Int) * 3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P07LogY ^ 2) * q11EdgeS001G035082P07LogH1)) = q11EdgeS001G035082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 0 5 q11EdgeS001G035082P07LogH1 q11EdgeS001G035082P07LogH0 q11EdgeS001G035082P07LogH1_exact hBridge32
theorem q11EdgeS001G035082P07LogP0_exact : (q11EdgeS001G035082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P07LogP0 := by
  have hBridge1 : q11EdgeS001G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P07LogP1_exact : (q11EdgeS001G035082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P07LogP1 := by
  have hBridge1 : q11EdgeS001G035082P07LogP1 = N3.frac (9922237042210853935129) (999802412567162769168409) := rfl
  have hBridge2 : q11EdgeS001G035082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt4 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge8 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge10 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9922237042210853935129 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 1 * 999802412567162769168409 := rfl
  have hBridge15 : (q11EdgeS001G035082P07LogP0 * (q11EdgeS001G035082P07LogY ^ 2)) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9922237042210853935129 : Int) * 999802412567162769168409 = (9922237042210853935129 : Int) * 999802412567162769168409 := rfl
  have hBridge19 : (q11EdgeS001G035082P07LogP0 * (q11EdgeS001G035082P07LogY ^ 2)) = q11EdgeS001G035082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 0 q11EdgeS001G035082P07LogP0 q11EdgeS001G035082P07LogP1 q11EdgeS001G035082P07LogP0_exact hBridge19
theorem q11EdgeS001G035082P07LogP2_exact : (q11EdgeS001G035082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P07LogP2 := by
  have hBridge1 : q11EdgeS001G035082P07LogP2 = N3.frac (98450787921821195215221317078795384540246641) (999604864175119153544022711535793990557403591281) := rfl
  have hBridge2 : q11EdgeS001G035082P07LogP1 = N3.frac (9922237042210853935129) (999802412567162769168409) := rfl
  have hBridge3 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt4 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge8 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge10 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge9.trans hBridge8
  have hInt11 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999604864175119153544022711535793990557403591281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9922237042210853935129 : Int) * (9922237042210853935129 : Int) * (999604864175119153544022711535793990557403591281 : Int) = (98450787921821195215221317078795384540246641 : Int) * 999802412567162769168409 * 999802412567162769168409 := rfl
  have hBridge15 : (q11EdgeS001G035082P07LogP1 * (q11EdgeS001G035082P07LogY ^ 2)) = N3.frac (98450787921821195215221317078795384540246641) (999604864175119153544022711535793990557403591281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999604864175119153544022711535793990557403591281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999604864175119153544022711535793990557403591281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98450787921821195215221317078795384540246641 : Int) * 999604864175119153544022711535793990557403591281 = (98450787921821195215221317078795384540246641 : Int) * 999604864175119153544022711535793990557403591281 := rfl
  have hBridge19 : (q11EdgeS001G035082P07LogP1 * (q11EdgeS001G035082P07LogY ^ 2)) = q11EdgeS001G035082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 1 q11EdgeS001G035082P07LogP1 q11EdgeS001G035082P07LogP2 q11EdgeS001G035082P07LogP1_exact hBridge19
theorem q11EdgeS001G035082P07LogP3_exact : (q11EdgeS001G035082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P07LogP3 := by
  have hBridge1 : q11EdgeS001G035082P07LogP3 = N3.frac (976852054752739199315048737566698318008579622939589696731074151689) (999407354816155182940484190776098782097121818145334374209257998493041929) := rfl
  have hBridge2 : q11EdgeS001G035082P07LogP2 = N3.frac (98450787921821195215221317078795384540246641) (999604864175119153544022711535793990557403591281) := rfl
  have hBridge3 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt4 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge8 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge10 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge9.trans hBridge8
  have hInt11 : (999604864175119153544022711535793990557403591281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999407354816155182940484190776098782097121818145334374209257998493041929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98450787921821195215221317078795384540246641 : Int) * (9922237042210853935129 : Int) * (999407354816155182940484190776098782097121818145334374209257998493041929 : Int) = (976852054752739199315048737566698318008579622939589696731074151689 : Int) * 999604864175119153544022711535793990557403591281 * 999802412567162769168409 := rfl
  have hBridge15 : (q11EdgeS001G035082P07LogP2 * (q11EdgeS001G035082P07LogY ^ 2)) = N3.frac (976852054752739199315048737566698318008579622939589696731074151689) (999407354816155182940484190776098782097121818145334374209257998493041929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999407354816155182940484190776098782097121818145334374209257998493041929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999407354816155182940484190776098782097121818145334374209257998493041929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (976852054752739199315048737566698318008579622939589696731074151689 : Int) * 999407354816155182940484190776098782097121818145334374209257998493041929 = (976852054752739199315048737566698318008579622939589696731074151689 : Int) * 999407354816155182940484190776098782097121818145334374209257998493041929 := rfl
  have hBridge19 : (q11EdgeS001G035082P07LogP2 * (q11EdgeS001G035082P07LogY ^ 2)) = q11EdgeS001G035082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 2 q11EdgeS001G035082P07LogP2 q11EdgeS001G035082P07LogP3 q11EdgeS001G035082P07LogP2_exact hBridge19
theorem q11EdgeS001G035082P07LogP4_exact : (q11EdgeS001G035082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P07LogP4 := by
  have hBridge1 : q11EdgeS001G035082P07LogP4 = N3.frac (9692557642427414134192662039187061684328186360993684277467345786537733356476721111782881) (999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961) := rfl
  have hBridge2 : q11EdgeS001G035082P07LogP3 = N3.frac (976852054752739199315048737566698318008579622939589696731074151689) (999407354816155182940484190776098782097121818145334374209257998493041929) := rfl
  have hBridge3 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt4 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge8 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge10 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge9.trans hBridge8
  have hInt11 : (999407354816155182940484190776098782097121818145334374209257998493041929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (976852054752739199315048737566698318008579622939589696731074151689 : Int) * (9922237042210853935129 : Int) * (999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961 : Int) = (9692557642427414134192662039187061684328186360993684277467345786537733356476721111782881 : Int) * 999407354816155182940484190776098782097121818145334374209257998493041929 * 999802412567162769168409 := rfl
  have hBridge15 : (q11EdgeS001G035082P07LogP3 * (q11EdgeS001G035082P07LogY ^ 2)) = N3.frac (9692557642427414134192662039187061684328186360993684277467345786537733356476721111782881) (999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9692557642427414134192662039187061684328186360993684277467345786537733356476721111782881 : Int) * 999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961 = (9692557642427414134192662039187061684328186360993684277467345786537733356476721111782881 : Int) * 999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961 := rfl
  have hBridge19 : (q11EdgeS001G035082P07LogP3 * (q11EdgeS001G035082P07LogY ^ 2)) = q11EdgeS001G035082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 3 q11EdgeS001G035082P07LogP3 q11EdgeS001G035082P07LogP4 q11EdgeS001G035082P07LogP3_exact hBridge19
theorem q11EdgeS001G035082P07LogP5_exact : (q11EdgeS001G035082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P07LogP5 := by
  have hBridge1 : q11EdgeS001G035082P07LogP5 = N3.frac (96171854473457193238931273207751396273778611156014174948846689189227129805242751536692766504980494347906726649) (999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049) := rfl
  have hBridge2 : q11EdgeS001G035082P07LogP4 = N3.frac (9692557642427414134192662039187061684328186360993684277467345786537733356476721111782881) (999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961) := rfl
  have hBridge3 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt4 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge8 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge10 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge9.trans hBridge8
  have hInt11 : (999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9692557642427414134192662039187061684328186360993684277467345786537733356476721111782881 : Int) * (9922237042210853935129 : Int) * (999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049 : Int) = (96171854473457193238931273207751396273778611156014174948846689189227129805242751536692766504980494347906726649 : Int) * 999209884482558411355002599093272168336085258395673930984743216003078254318251165952956099220961 * 999802412567162769168409 := rfl
  have hBridge15 : (q11EdgeS001G035082P07LogP4 * (q11EdgeS001G035082P07LogY ^ 2)) = N3.frac (96171854473457193238931273207751396273778611156014174948846689189227129805242751536692766504980494347906726649) (999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96171854473457193238931273207751396273778611156014174948846689189227129805242751536692766504980494347906726649 : Int) * 999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049 = (96171854473457193238931273207751396273778611156014174948846689189227129805242751536692766504980494347906726649 : Int) * 999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049 := rfl
  have hBridge19 : (q11EdgeS001G035082P07LogP4 * (q11EdgeS001G035082P07LogY ^ 2)) = q11EdgeS001G035082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 4 q11EdgeS001G035082P07LogP4 q11EdgeS001G035082P07LogP5 q11EdgeS001G035082P07LogP4_exact hBridge19
theorem q11EdgeS001G035082P07LogP6_exact : (q11EdgeS001G035082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P07LogP6 := by
  have hBridge1 : q11EdgeS001G035082P07LogP6 = N3.frac (954239936874648582521057806989733097713143497569388775354913003195278951400593597932976907525789620158116459528320208355790981552721) (998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041) := rfl
  have hBridge2 : q11EdgeS001G035082P07LogP5 = N3.frac (96171854473457193238931273207751396273778611156014174948846689189227129805242751536692766504980494347906726649) (999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049) := rfl
  have hBridge3 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hInt4 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge8 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge10 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge9.trans hBridge8
  have hInt11 : (999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96171854473457193238931273207751396273778611156014174948846689189227129805242751536692766504980494347906726649 : Int) * (9922237042210853935129 : Int) * (998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041 : Int) = (954239936874648582521057806989733097713143497569388775354913003195278951400593597932976907525789620158116459528320208355790981552721 : Int) * 999012453166617916667193685063890022476709832956465156933150509160093548277617526848265730782067594334502367314711821049 * 999802412567162769168409 := rfl
  have hBridge15 : (q11EdgeS001G035082P07LogP5 * (q11EdgeS001G035082P07LogY ^ 2)) = N3.frac (954239936874648582521057806989733097713143497569388775354913003195278951400593597932976907525789620158116459528320208355790981552721) (998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (954239936874648582521057806989733097713143497569388775354913003195278951400593597932976907525789620158116459528320208355790981552721 : Int) * 998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041 = (954239936874648582521057806989733097713143497569388775354913003195278951400593597932976907525789620158116459528320208355790981552721 : Int) * 998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041 := rfl
  have hBridge19 : (q11EdgeS001G035082P07LogP5 * (q11EdgeS001G035082P07LogY ^ 2)) = q11EdgeS001G035082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07LogY ^ 2) 5 q11EdgeS001G035082P07LogP5 q11EdgeS001G035082P07LogP6 q11EdgeS001G035082P07LogP5_exact hBridge19
def q11EdgeS001G035082P07LogPositive : QI := ⟨((16947720691 : Rat) / 34359738368), ((271163531057 : Rat) / 549755813888)⟩
theorem q11EdgeS001G035082P07LogPositive_exact : logPos q11EdgeS001G035082P07LogArgument q11EdgeS001G035082P07LogK = q11EdgeS001G035082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P07LogArgument q11EdgeS001G035082P07LogK q11EdgeS001G035082P07LogDown q11EdgeS001G035082P07LogUp q11EdgeS001G035082P07LogY q11EdgeS001G035082P07LogH0 q11EdgeS001G035082P07LogP6 q11EdgeS001G035082P07LogPositive
    q11EdgeS001G035082P07LogDown_exact q11EdgeS001G035082P07LogUp_exact q11EdgeS001G035082P07LogY_exact q11EdgeS001G035082P07LogH0_exact q11EdgeS001G035082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P07LogDown = N3.frac (450145387515) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G035082P07LogUp = N3.frac (900290775031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P07LogY = N3.frac (-99610426373) (999901201403) := rfl
  have hBridge7 : q11EdgeS001G035082P07LogH0 = N3.frac (3473097952210923075315439224687590318045060987722529123393842736087863267509774985613845562566019272527074218757415467430412) (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785) := rfl
  have hBridge8 : q11EdgeS001G035082P07LogP6 = N3.frac (954239936874648582521057806989733097713143497569388775354913003195278951400593597932976907525789620158116459528320208355790981552721) (998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450145387515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450145387514 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999901201403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999901201402 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99610426373 : Int) * 1 < (0 : Int) * 999901201403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99610426372 rfl
  have hBridge16 : q11EdgeS001G035082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082P07LogY) = N3.frac (99610426373) (999901201403) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99610426373) (999901201403))
  have hInt18 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99610426373 : Int) * (3473097952210923075315439224687590318045060987722529123393842736087863267509774985613845562566019272527074218757415467430412 : Int) * (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 : Int) = (-345956767854923225560075292640899419302415200813829644199170603744620974067173644262285097619375227697757148116642028966248434027055676 : Int) * 999901201403 * 3461578150222331081251826118746378927881799571194151768773366514239724144781944730529240757159864214369050702745476459934785 := rfl
  have hBridge22 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0) = N3.frac (-345956767854923225560075292640899419302415200813829644199170603744620974067173644262285097619375227697757148116642028966248434027055676) (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-345956767854923225560075292640899419302415200813829644199170603744620974067173644262285097619375227697757148116642028966248434027055676 : Int) * (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 : Int) = (-691913535709846451120150585281798838604830401627659288398341207489241948134347288524570195238750455395514296233284057932496868054111352 : Int) * 1 * 3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) = N3.frac (-691913535709846451120150585281798838604830401627659288398341207489241948134347288524570195238750455395514296233284057932496868054111352) (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (998716379333948801044562272778090647517581476760575104488112594164069052333474112127124573130062108031386439200347173209017958864450181843505278081262780523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99610426373 : Int) * (954239936874648582521057806989733097713143497569388775354913003195278951400593597932976907525789620158116459528320208355790981552721 : Int) * (998716379333948801044562272778090647517581476760575104488112594164069052333474112127124573130062108031386439200347173209017958864450181843505278081262780523 : Int) = (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933 : Int) * 999901201403 * 998815060860624300337979771805359397183103933181278596560118862933880154996553914193681767274933351959828577464161138147248830228286627752041041 := rfl
  have hBridge32 : ((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) = N3.frac (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933) (998716379333948801044562272778090647517581476760575104488112594164069052333474112127124573130062108031386439200347173209017958864450181843505278081262780523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999901201403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99610426373 : Int) * (-99610426373 : Int) * (999802412567162769168409 : Int) = (9922237042210853935129 : Int) * 999901201403 * 999901201403 := rfl
  have hBridge37 : (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) = N3.frac (9922237042210853935129) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082P07LogY ^ 2) = (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogY) := pow_two q11EdgeS001G035082P07LogY
  have hBridge39 : (q11EdgeS001G035082P07LogY ^ 2) = N3.frac (9922237042210853935129) (999802412567162769168409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 999802412567162769168409 - (9922237042210853935129 : Int) * 1) * (999802412567162769168409 : Int) = (989880175524951915233280 : Int) * 1 * 999802412567162769168409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2)) = N3.frac (989880175524951915233280) (999802412567162769168409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (998716379333948801044562272778090647517581476760575104488112594164069052333474112127124573130062108031386439200347173209017958864450181843505278081262780523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (999802412567162769168409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (988804920300512699663549268656456925264042793684506609142724113522239848012604485631626361242054251423432902932535722529162154237163122067909851027246940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (989880175524951915233280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933 : Int) * 999802412567162769168409 * (988804920300512699663549268656456925264042793684506609142724113522239848012604485631626361242054251423432902932535722529162154237163122067909851027246940160 : Int) = (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933 : Int) * 998716379333948801044562272778090647517581476760575104488112594164069052333474112127124573130062108031386439200347173209017958864450181843505278081262780523 * (989880175524951915233280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))) = N3.frac (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933) (988804920300512699663549268656456925264042793684506609142724113522239848012604485631626361242054251423432902932535722529162154237163122067909851027246940160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (988804920300512699663549268656456925264042793684506609142724113522239848012604485631626361242054251423432902932535722529162154237163122067909851027246940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933 : Int) * (494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080 : Int) = (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933 : Int) * 1 * 988804920300512699663549268656456925264042793684506609142724113522239848012604485631626361242054251423432902932535722529162154237163122067909851027246940160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2)))) = N3.frac (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933) (494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G035082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G035082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G035082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900290775031 : Int) * 549755813888 - (450145387515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G035082P07LogUp - q11EdgeS001G035082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900290775030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450145387515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (900290775030 : Int) = (1 : Int) * 1099511627776 * (450145387515 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082P07LogUp - q11EdgeS001G035082P07LogDown) / q11EdgeS001G035082P07LogDown) = N3.frac (1) (900290775030) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22841393658941843362227988105964154973599388534112102671196927022363740489091163618090568944691453207881300057741575190423645762878468119768717558729404317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-691913535709846451120150585281798838604830401627659288398341207489241948134347288524570195238750455395514296233284057932496868054111352 : Int) * 494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080 - (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933 : Int) * 3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355) * (22841393658941843362227988105964154973599388534112102671196927022363740489091163618090568944691453207881300057741575190423645762878468119768717558729404317696 : Int) = (-4566076614514744013841262522233069731607362299681062057460930429781447225971055868058602700287135729660821309838941300519147918473608556795690405465821139735 : Int) * 3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 * 494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) = N3.frac (-4566076614514744013841262522233069731607362299681062057460930429781447225971055868058602700287135729660821309838941300519147918473608556795690405465821139735) (22841393658941843362227988105964154973599388534112102671196927022363740489091163618090568944691453207881300057741575190423645762878468119768717558729404317696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22841393658941843362227988105964154973599388534112102671196927022363740489091163618090568944691453207881300057741575190423645762878468119768717558729404317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4566076614514744013841262522233069731607362299681062057460930429781447225971055868058602700287135729660821309838941300519147918473608556795690405465821139735 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 22841393658941843362227988105964154973599388534112102671196927022363740489091163618090568944691453207881300057741575190423645762878468119768717558729404317696) * (10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 : Int) = (5372224331016830318718184566860496463736306596882879634802384448062711688790959407627637230669793070768777144432516334210057942205090200972596772420317942645942529358092541 : Int) * 22841393658941843362227988105964154973599388534112102671196927022363740489091163618090568944691453207881300057741575190423645762878468119768717558729404317696 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) + ((q11EdgeS001G035082P07LogK : Rat) * L2.lo)) = N3.frac (5372224331016830318718184566860496463736306596882879634802384448062711688790959407627637230669793070768777144432516334210057942205090200972596772420317942645942529358092541) (10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-691913535709846451120150585281798838604830401627659288398341207489241948134347288524570195238750455395514296233284057932496868054111352 : Int) * 494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080 + (95052246974228350359462643405227653496676295039019305066103198648603647729685473815397961235806896557447696210205174422792536956134716388310933 : Int) * 3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355) * (114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480 : Int) = (-22830383072529805931104219113299276916783596322489845838996625229966696452079624455041898812532964790213163762985165666946624801784712631904717788357706047629 : Int) * 3461236151157683259702928945322158830244894485214682584964006637217150479514773249518932925105581602079960533295823342812446916530503355 * 494402460150256349831774634328228462632021396842253304571362056761119924006302242815813180621027125711716451466267861264581077118581561033954925513623470080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) = N3.frac (-22830383072529805931104219113299276916783596322489845838996625229966696452079624455041898812532964790213163762985165666946624801784712631904717788357706047629) (114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900290775030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22830383072529805931104219113299276916783596322489845838996625229966696452079624455041898812532964790213163762985165666946624801784712631904717788357706047629 : Int) * 900290775030 + (1 : Int) * 114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480) * (114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480 : Int) = (-22830383072402950284615001729708443811754728530617679972458233189506398640077707887491377903259028025232717125519627823170827209458117592602449596817283408013 : Int) * 114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480 * 900290775030 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) + ((q11EdgeS001G035082P07LogUp - q11EdgeS001G035082P07LogDown) / q11EdgeS001G035082P07LogDown)) = N3.frac (-22830383072402950284615001729708443811754728530617679972458233189506398640077707887491377903259028025232717125519627823170827209458117592602449596817283408013) (114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22830383072402950284615001729708443811754728530617679972458233189506398640077707887491377903259028025232717125519627823170827209458117592602449596817283408013 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480) * (10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 : Int) = (5372224331033116194487372289042924257534106938328559403337465920657106182192825947383787886475581725206971635666202394682958226323612183864453982515362520364757721370273539 : Int) * 114206968294709216811139940529820774867996942670560513355984635111818702445455818090452844723457266039406500288707875952118228814392340598843587793647021588480 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) + ((q11EdgeS001G035082P07LogUp - q11EdgeS001G035082P07LogDown) / q11EdgeS001G035082P07LogDown)) + ((q11EdgeS001G035082P07LogK : Rat) * L2.hi)) = N3.frac (5372224331033116194487372289042924257534106938328559403337465920657106182192825947383787886475581725206971635666202394682958226323612183864453982515362520364757721370273539) (10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542327062112 : Int) * 10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 ≤ (5372224331016830318718184566860496463736306596882879634802384448062711688790959407627637230669793070768777144432516334210057942205090200972596772420317942645942529358092541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515731228979756230954061279574872100911285465234638097750716985265859201786122468229030326274517986951967704785391350916271232909891737001382066951902896262998153354018816 rfl
  have hInt115 : (5372224331016830318718184566860496463736306596882879634802384448062711688790959407627637230669793070768777144432516334210057942205090200972596772420317942645942529358092541 : Int) * 1099511627776 < ((542327062112 : Int)+1) * 10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8375894012748951732144459049883438490595380972921538789378555009498345056699272781180916565839860564474586048944226335557406289214621946207425667885345103737001846645981183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) + ((q11EdgeS001G035082P07LogK : Rat) * L2.lo))) = N3.frac (542327062112) 1099511627776 := root129_rdn_cert (542327062112 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542327062114 : Int)-1) * 10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 < (5372224331033116194487372289042924257534106938328559403337465920657106182192825947383787886475581725206971635666202394682958226323612183864453982515362520364757721370273539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9530615763988356749970387732320491940592578411916798103663268243878825787294552891731671798932131278351736706175137391331580431450522901157057651011687487694120084270219263 rfl
  have hInt119 : (5372224331033116194487372289042924257534106938328559403337465920657106182192825947383787886475581725206971635666202394682958226323612183864453982515362520364757721370273539 : Int) * 1099511627776 ≤ (542327062114 : Int) * 10891625241728707963098520329458310591506666438156176887129271994764204258485395249409946892114378551426553753729617686473677522124513683208807734837248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1361009477740351213128132597137818650914088026239378783466003750885378471190842357678275093182247273074817047554480295142097090673990782051750083825560512305879915729780736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) + ((q11EdgeS001G035082P07LogUp - q11EdgeS001G035082P07LogDown) / q11EdgeS001G035082P07LogDown)) + ((q11EdgeS001G035082P07LogK : Rat) * L2.hi))) = N3.frac (542327062114) 1099511627776 := root129_rup_cert (542327062114 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082P07LogPositive.lo = N3.frac (16947720691) (34359738368) := rfl
  have hBridge122 : q11EdgeS001G035082P07LogPositive.hi = N3.frac (271163531057) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542327062112 : Int) * 34359738368 = (16947720691 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) + ((q11EdgeS001G035082P07LogK : Rat) * L2.lo))) = q11EdgeS001G035082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542327062114 : Int) * 549755813888 = (271163531057 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082P07LogY * q11EdgeS001G035082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P07LogY) * q11EdgeS001G035082P07LogP6) / ((1 : Rat) - (q11EdgeS001G035082P07LogY ^ 2))))) + ((q11EdgeS001G035082P07LogUp - q11EdgeS001G035082P07LogDown) / q11EdgeS001G035082P07LogDown)) + ((q11EdgeS001G035082P07LogK : Rat) * L2.hi))) = q11EdgeS001G035082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082P07LogValue : QI := ⟨((16947720691 : Rat) / 34359738368), ((271163531057 : Rat) / 549755813888)⟩
theorem q11EdgeS001G035082P07LogValue_exact : logI q11EdgeS001G035082P07LogArgument = q11EdgeS001G035082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P07LogArgument q11EdgeS001G035082P07LogK q11EdgeS001G035082P07LogPositive q11EdgeS001G035082P07LogValue q11EdgeS001G035082P07LogK_exact q11EdgeS001G035082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P07LogArgument = N3.frac (644002097048939938656677248045188258353369) (393255053620713455304967129633457906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393255053620713455304967129633457906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393255053620713455304967129633457906640624 rfl
  have hInt7 : (0 : Int) * 393255053620713455304967129633457906640625 < (644002097048939938656677248045188258353369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644002097048939938656677248045188258353368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P07LogPositive.lo = N3.frac (16947720691) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G035082P07LogPositive.hi = N3.frac (271163531057) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G035082P07LogValue.lo = N3.frac (16947720691) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G035082P07LogValue.hi = N3.frac (271163531057) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16947720691 : Int) * 34359738368 = (16947720691 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G035082P07LogPositive.lo = q11EdgeS001G035082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271163531057 : Int) * 549755813888 = (271163531057 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G035082P07LogPositive.hi = q11EdgeS001G035082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P07AtanMagnitude : Rat := ((798196425602935751963 : Rat) / 82973268006250000000)
def q11EdgeS001G035082P07AtanReduced : Rat := ((82973268006250000000 : Rat) / 798196425602935751963)
def q11EdgeS001G035082P07AtanRatio : Rat := ((82973268006250000000 : Rat) / 798196425602935751963)
def q11EdgeS001G035082P07AtanDown : Rat := ((114295266229 : Rat) / 1099511627776)
def q11EdgeS001G035082P07AtanUp : Rat := ((57147633115 : Rat) / 549755813888)
def q11EdgeS001G035082P07AtanIndex : Nat := 0
theorem q11EdgeS001G035082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P07AtanArgument = q11EdgeS001G035082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P07AtanArgument = N3.frac (798196425602935751963) (82973268006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82973268006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82973268006249999999 rfl
  have hInt5 : (0 : Int) * 82973268006250000000 ≤ (798196425602935751963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798196425602935751963 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P07AtanMagnitude = N3.frac (798196425602935751963) (82973268006250000000) := rfl
  have hInt8 : (82973268006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82973268006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798196425602935751963 : Int) * 82973268006250000000 = (798196425602935751963 : Int) * 82973268006250000000 := rfl
  have hBridge11 : q11EdgeS001G035082P07AtanArgument = q11EdgeS001G035082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P07AtanMagnitude = q11EdgeS001G035082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P07AtanMagnitude = N3.frac (798196425602935751963) (82973268006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82973268006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82973268006249999999 rfl
  have hInt5 : (1 : Int) * 82973268006250000000 < (798196425602935751963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715223157596685751962 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82973268006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82973268006250000000 * (798196425602935751963 : Int) = (82973268006250000000 : Int) * 1 * (798196425602935751963 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P07AtanMagnitude) = N3.frac (82973268006250000000) (798196425602935751963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P07AtanReduced = N3.frac (82973268006250000000) (798196425602935751963) := rfl
  have hInt14 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82973268006250000000 : Int) * 798196425602935751963 = (82973268006250000000 : Int) * 798196425602935751963 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P07AtanMagnitude) = q11EdgeS001G035082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P07AtanIndex_exact : atIdx q11EdgeS001G035082P07AtanReduced = q11EdgeS001G035082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P07AtanReduced = N3.frac (82973268006250000000) (798196425602935751963) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (798196425602935751963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798196425602935751962 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82973268006250000000 : Int) * 8 < (1 : Int) * 798196425602935751963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134410281552935751962 rfl
  have hBridge13 : q11EdgeS001G035082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P07AtanIndex]
theorem q11EdgeS001G035082P07AtanRatio_exact : (q11EdgeS001G035082P07AtanReduced - (q11EdgeS001G035082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P07AtanReduced * ((q11EdgeS001G035082P07AtanIndex : Rat) / 4)) = q11EdgeS001G035082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P07AtanReduced = N3.frac (82973268006250000000) (798196425602935751963) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82973268006250000000 : Int) * 1 - (0 : Int) * 798196425602935751963) * (798196425602935751963 : Int) = (82973268006250000000 : Int) * 798196425602935751963 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P07AtanReduced - ((q11EdgeS001G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (82973268006250000000) (798196425602935751963) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82973268006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 798196425602935751963 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P07AtanReduced * ((q11EdgeS001G035082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P07AtanReduced * ((q11EdgeS001G035082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82973268006250000000 : Int) * 1 * (798196425602935751963 : Int) = (82973268006250000000 : Int) * 798196425602935751963 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P07AtanReduced - ((q11EdgeS001G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P07AtanReduced * ((q11EdgeS001G035082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82973268006250000000) (798196425602935751963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P07AtanRatio = N3.frac (82973268006250000000) (798196425602935751963) := rfl
  have hInt35 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (798196425602935751963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82973268006250000000 : Int) * 798196425602935751963 = (82973268006250000000 : Int) * 798196425602935751963 := rfl
  have hBridge38 : ((q11EdgeS001G035082P07AtanReduced - ((q11EdgeS001G035082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P07AtanReduced * ((q11EdgeS001G035082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P07AtanDown_exact : rdn q11EdgeS001G035082P07AtanRatio = q11EdgeS001G035082P07AtanDown := by
  have hBridge1 : q11EdgeS001G035082P07AtanRatio = N3.frac (82973268006250000000) (798196425602935751963) := rfl
  have hInt2 : 0 < (798196425602935751963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114295266229 : Int) * 798196425602935751963 ≤ (82973268006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122506027006605642473 rfl
  have hInt4 : (82973268006250000000 : Int) * 1099511627776 < ((114295266229 : Int)+1) * 798196425602935751963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675690398596330109489 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P07AtanRatio) = N3.frac (114295266229) 1099511627776 := root129_rdn_cert (114295266229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114295266229 : Int) * 1099511627776 = (114295266229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P07AtanRatio) = q11EdgeS001G035082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P07AtanUp_exact : rup q11EdgeS001G035082P07AtanRatio = q11EdgeS001G035082P07AtanUp := by
  have hBridge1 : q11EdgeS001G035082P07AtanRatio = N3.frac (82973268006250000000) (798196425602935751963) := rfl
  have hInt2 : 0 < (798196425602935751963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114295266230 : Int)-1) * 798196425602935751963 < (82973268006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122506027006605642472 rfl
  have hInt4 : (82973268006250000000 : Int) * 1099511627776 ≤ (114295266230 : Int) * 798196425602935751963 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675690398596330109490 rfl
  have hBridge5 : (rup q11EdgeS001G035082P07AtanRatio) = N3.frac (114295266230) 1099511627776 := root129_rup_cert (114295266230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P07AtanUp = N3.frac (57147633115) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114295266230 : Int) * 549755813888 = (57147633115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P07AtanRatio) = q11EdgeS001G035082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P07AtanH0 : Rat := ((8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G035082P07AtanH1 : Rat := ((2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G035082P07AtanH2 : Rat := ((1215053106566427644330565721342672957444154780450378759573510576947490273293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G035082P07AtanH3 : Rat := ((143483375997918175122006464016908896072529266708495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G035082P07AtanH4 : Rat := ((13180613344819699030843967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G035082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P07AtanP1 : Rat := ((13063407882357987880441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G035082P07AtanP2 : Rat := ((170652625500852809322155021394466639710354481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G035082P07AtanP3 : Rat := ((2229304853112926358715625026957512734429729044625012644813956606121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G035082P07AtanP4 : Rat := ((29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G035082P07AtanP5 : Rat := ((380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G035082P07AtanP6 : Rat := ((4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G035082P07AtanH6_exact : hsum (-q11EdgeS001G035082P07AtanDown ^ 2) 6 0 = q11EdgeS001G035082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge8 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (-13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P07AtanH5_exact : hsum (-q11EdgeS001G035082P07AtanDown ^ 2) 5 1 = q11EdgeS001G035082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge8 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (-13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13063407882357987880441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH6)) = q11EdgeS001G035082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P07AtanDown ^ 2) 5 0 q11EdgeS001G035082P07AtanH6 q11EdgeS001G035082P07AtanH5 q11EdgeS001G035082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_714dc45bd1bfff87 : q11EdgeS001G035082P07AtanH4 = N3.frac (13180613344819699030843967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanH4_exact : hsum (-q11EdgeS001G035082P07AtanDown ^ 2) 4 2 = q11EdgeS001G035082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge8 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (-13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P07AtanH4 = N3.frac (13180613344819699030843967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_714dc45bd1bfff87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13063407882357987880441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13063407882357987880441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH5) = N3.frac (-13063407882357987880441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13063407882357987880441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13180613344819699030843967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH5)) = N3.frac (13180613344819699030843967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13180613344819699030843967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13180613344819699030843967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH5)) = q11EdgeS001G035082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P07AtanDown ^ 2) 4 1 q11EdgeS001G035082P07AtanH5 q11EdgeS001G035082P07AtanH4 q11EdgeS001G035082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_779692e98d95cea5 : q11EdgeS001G035082P07AtanH3 = N3.frac (143483375997918175122006464016908896072529266708495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanH3_exact : hsum (-q11EdgeS001G035082P07AtanDown ^ 2) 3 3 = q11EdgeS001G035082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge8 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (-13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P07AtanH3 = N3.frac (143483375997918175122006464016908896072529266708495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_779692e98d95cea5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P07AtanH4 = N3.frac (13180613344819699030843967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_714dc45bd1bfff87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13063407882357987880441 : Int) * (13180613344819699030843967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-172183728263030540022619203143303267629722149447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH4) = N3.frac (-172183728263030540022619203143303267629722149447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-172183728263030540022619203143303267629722149447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143483375997918175122006464016908896072529266708495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH4)) = N3.frac (143483375997918175122006464016908896072529266708495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143483375997918175122006464016908896072529266708495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143483375997918175122006464016908896072529266708495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH4)) = q11EdgeS001G035082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P07AtanDown ^ 2) 3 2 q11EdgeS001G035082P07AtanH4 q11EdgeS001G035082P07AtanH3 q11EdgeS001G035082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d85bea12b3f499db : q11EdgeS001G035082P07AtanH2 = N3.frac (1215053106566427644330565721342672957444154780450378759573510576947490273293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanH2_exact : hsum (-q11EdgeS001G035082P07AtanDown ^ 2) 2 4 = q11EdgeS001G035082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge8 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (-13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P07AtanH2 = N3.frac (1215053106566427644330565721342672957444154780450378759573510576947490273293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d85bea12b3f499db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P07AtanH3 = N3.frac (143483375997918175122006464016908896072529266708495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_779692e98d95cea5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13063407882357987880441 : Int) * (143483375997918175122006464016908896072529266708495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1874381864998539214131889334433914804858312016885035680952504109659046295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH3) = N3.frac (-1874381864998539214131889334433914804858312016885035680952504109659046295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1874381864998539214131889334433914804858312016885035680952504109659046295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215053106566427644330565721342672957444154780450378759573510576947490273293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH3)) = N3.frac (1215053106566427644330565721342672957444154780450378759573510576947490273293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215053106566427644330565721342672957444154780450378759573510576947490273293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215053106566427644330565721342672957444154780450378759573510576947490273293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH3)) = q11EdgeS001G035082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P07AtanDown ^ 2) 2 3 q11EdgeS001G035082P07AtanH3 q11EdgeS001G035082P07AtanH2 q11EdgeS001G035082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_edc17255b746ba5e : q11EdgeS001G035082P07AtanH1 = N3.frac (2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanH1_exact : hsum (-q11EdgeS001G035082P07AtanDown ^ 2) 1 5 = q11EdgeS001G035082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge8 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (-13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P07AtanH1 = N3.frac (2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edc17255b746ba5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P07AtanH2 = N3.frac (1215053106566427644330565721342672957444154780450378759573510576947490273293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d85bea12b3f499db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13063407882357987880441 : Int) * (1215053106566427644330565721342672957444154780450378759573510576947490273293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15872734329803431131773572789269977368158135862444339360176149824821579724825037374116624899362213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH2) = N3.frac (-15872734329803431131773572789269977368158135862444339360176149824821579724825037374116624899362213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15872734329803431131773572789269977368158135862444339360176149824821579724825037374116624899362213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH2)) = N3.frac (2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH2)) = q11EdgeS001G035082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P07AtanDown ^ 2) 1 4 q11EdgeS001G035082P07AtanH2 q11EdgeS001G035082P07AtanH1 q11EdgeS001G035082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8667c4b7f01c99cc : q11EdgeS001G035082P07AtanH0 = N3.frac (8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanH0_exact : hsum (-q11EdgeS001G035082P07AtanDown ^ 2) 0 6 = q11EdgeS001G035082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge8 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (-13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P07AtanH0 = N3.frac (8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8667c4b7f01c99cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P07AtanH1 = N3.frac (2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edc17255b746ba5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13063407882357987880441 : Int) * (2451192292158847714034476497836562714997965587459489609928656907209842203551814797902404585512383067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32020924710563035156778924618814009649151283077558146988320802194728817025292971647986092190555468556395951244114188892547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH1) = N3.frac (-32020924710563035156778924618814009649151283077558146988320802194728817025292971647986092190555468556395951244114188892547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32020924710563035156778924618814009649151283077558146988320802194728817025292971647986092190555468556395951244114188892547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH1)) = N3.frac (8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P07AtanDown ^ 2)) * q11EdgeS001G035082P07AtanH1)) = q11EdgeS001G035082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P07AtanDown ^ 2) 0 5 q11EdgeS001G035082P07AtanH1 q11EdgeS001G035082P07AtanH0 q11EdgeS001G035082P07AtanH1_exact hBridge33
theorem q11EdgeS001G035082P07AtanP0_exact : (q11EdgeS001G035082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_71f06d01734a56c9 : q11EdgeS001G035082P07AtanP1 = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanP1_exact : (q11EdgeS001G035082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P07AtanP1 = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_71f06d01734a56c9
  have hBridge2 : q11EdgeS001G035082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge10 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13063407882357987880441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P07AtanP0 * (q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13063407882357987880441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13063407882357987880441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P07AtanP0 * (q11EdgeS001G035082P07AtanDown ^ 2)) = q11EdgeS001G035082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07AtanDown ^ 2) 0 q11EdgeS001G035082P07AtanP0 q11EdgeS001G035082P07AtanP1 q11EdgeS001G035082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b917f6a11125af21 : q11EdgeS001G035082P07AtanP2 = N3.frac (170652625500852809322155021394466639710354481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanP2_exact : (q11EdgeS001G035082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P07AtanP2 = N3.frac (170652625500852809322155021394466639710354481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b917f6a11125af21
  have hBridge2 : q11EdgeS001G035082P07AtanP1 = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_71f06d01734a56c9
  have hBridge3 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge10 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13063407882357987880441 : Int) * (13063407882357987880441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (170652625500852809322155021394466639710354481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P07AtanP1 * (q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (170652625500852809322155021394466639710354481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170652625500852809322155021394466639710354481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (170652625500852809322155021394466639710354481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P07AtanP1 * (q11EdgeS001G035082P07AtanDown ^ 2)) = q11EdgeS001G035082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07AtanDown ^ 2) 1 q11EdgeS001G035082P07AtanP1 q11EdgeS001G035082P07AtanP2 q11EdgeS001G035082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b28c61cb54de158 : q11EdgeS001G035082P07AtanP3 = N3.frac (2229304853112926358715625026957512734429729044625012644813956606121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanP3_exact : (q11EdgeS001G035082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P07AtanP3 = N3.frac (2229304853112926358715625026957512734429729044625012644813956606121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b28c61cb54de158
  have hBridge2 : q11EdgeS001G035082P07AtanP2 = N3.frac (170652625500852809322155021394466639710354481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b917f6a11125af21
  have hBridge3 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge10 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170652625500852809322155021394466639710354481 : Int) * (13063407882357987880441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2229304853112926358715625026957512734429729044625012644813956606121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P07AtanP2 * (q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (2229304853112926358715625026957512734429729044625012644813956606121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2229304853112926358715625026957512734429729044625012644813956606121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2229304853112926358715625026957512734429729044625012644813956606121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P07AtanP2 * (q11EdgeS001G035082P07AtanDown ^ 2)) = q11EdgeS001G035082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07AtanDown ^ 2) 2 q11EdgeS001G035082P07AtanP2 q11EdgeS001G035082P07AtanP3 q11EdgeS001G035082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_167bef474187d4b2 : q11EdgeS001G035082P07AtanP4 = N3.frac (29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanP4_exact : (q11EdgeS001G035082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P07AtanP4 = N3.frac (29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_167bef474187d4b2
  have hBridge2 : q11EdgeS001G035082P07AtanP3 = N3.frac (2229304853112926358715625026957512734429729044625012644813956606121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3b28c61cb54de158
  have hBridge3 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge10 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2229304853112926358715625026957512734429729044625012644813956606121 : Int) * (13063407882357987880441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P07AtanP3 * (q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P07AtanP3 * (q11EdgeS001G035082P07AtanDown ^ 2)) = q11EdgeS001G035082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07AtanDown ^ 2) 3 q11EdgeS001G035082P07AtanP3 q11EdgeS001G035082P07AtanP4 q11EdgeS001G035082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a684f1ca85b57e7 : q11EdgeS001G035082P07AtanP5 = N3.frac (380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanP5_exact : (q11EdgeS001G035082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P07AtanP5 = N3.frac (380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a684f1ca85b57e7
  have hBridge2 : q11EdgeS001G035082P07AtanP4 = N3.frac (29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_167bef474187d4b2
  have hBridge3 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge10 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29122318590334318549753986721688760984533748647438484744155551332376812741922206676779361 : Int) * (13063407882357987880441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P07AtanP4 * (q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P07AtanP4 * (q11EdgeS001G035082P07AtanDown ^ 2)) = q11EdgeS001G035082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07AtanDown ^ 2) 4 q11EdgeS001G035082P07AtanP4 q11EdgeS001G035082P07AtanP5 q11EdgeS001G035082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_24c864dd2c2a5b10 : q11EdgeS001G035082P07AtanP6 = N3.frac (4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanP6_exact : (q11EdgeS001G035082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P07AtanP6 = N3.frac (4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_24c864dd2c2a5b10
  have hBridge2 : q11EdgeS001G035082P07AtanP5 = N3.frac (380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a684f1ca85b57e7
  have hBridge3 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114295266229 : Int) * (114295266229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13063407882357987880441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P07AtanDown ^ 2) = (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanDown) := pow_two q11EdgeS001G035082P07AtanDown
  have hBridge10 : (q11EdgeS001G035082P07AtanDown ^ 2) = N3.frac (13063407882357987880441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (380436726225513903063636352988240839304659269884899433777867136446919817350745935224488423174653183816604378201 : Int) * (13063407882357987880441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P07AtanP5 * (q11EdgeS001G035082P07AtanDown ^ 2)) = N3.frac (4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P07AtanP5 * (q11EdgeS001G035082P07AtanDown ^ 2)) = q11EdgeS001G035082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P07AtanDown ^ 2) 5 q11EdgeS001G035082P07AtanP5 q11EdgeS001G035082P07AtanP6 q11EdgeS001G035082P07AtanP5_exact hBridge19
def q11EdgeS001G035082P07AtanSeries : QI := ⟨((16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Rat) / (45045 * 2 ^ 520)), ((16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G035082P07AtanShifted : QI := ⟨((16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Rat) / (45045 * 2 ^ 520)), ((16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G035082P07AtanPositive : QI := ⟨((4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G035082P07AtanValue : QI := ⟨((806611297539 : Rat) / 549755813888), ((201652824385 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2f2080394803cafd : q11EdgeS001G035082P07AtanSeries.lo = N3.frac (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b693bafe5856ce42 : q11EdgeS001G035082P07AtanSeries.hi = N3.frac (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanSeries_exact : atser q11EdgeS001G035082P07AtanRatio = q11EdgeS001G035082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P07AtanRatio q11EdgeS001G035082P07AtanDown q11EdgeS001G035082P07AtanUp q11EdgeS001G035082P07AtanH0 q11EdgeS001G035082P07AtanP6 q11EdgeS001G035082P07AtanSeries
    q11EdgeS001G035082P07AtanDown_exact q11EdgeS001G035082P07AtanUp_exact q11EdgeS001G035082P07AtanH0_exact q11EdgeS001G035082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P07AtanDown = N3.frac (114295266229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082P07AtanUp = N3.frac (57147633115) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G035082P07AtanH0 = N3.frac (8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8667c4b7f01c99cc
  have hBridge7 : q11EdgeS001G035082P07AtanP6 = N3.frac (4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_24c864dd2c2a5b10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114295266229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114295266229 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (114295266229 : Int) * (8915474902860575228000981006371622134903279289075701324969913868218615193263061767743735056925122117369008539641455875655293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1018996577580417359352454499596416897219359659510049134272324350983245845487705931975941562978097302523027016072094699513178033268000097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanH0) = N3.frac (1018996577580417359352454499596416897219359659510049134272324350983245845487705931975941562978097302523027016072094699513178033268000097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114295266229 : Int) * (4969800128112846168045475801542047947835036940198670352272924317740041513996077773907515899938826756217060834296430944496016734666641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (568024628747576060131680129316225538935688651254056580064843100164466232455693938830549199407558728915737448967799428705686154918762986660166789 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanP6) = N3.frac (568024628747576060131680129316225538935688651254056580064843100164466232455693938830549199407558728915737448967799428705686154918762986660166789) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (568024628747576060131680129316225538935688651254056580064843100164466232455693938830549199407558728915737448967799428705686154918762986660166789 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (568024628747576060131680129316225538935688651254056580064843100164466232455693938830549199407558728915737448967799428705686154918762986660166789 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanP6) / (13 : Rat)) = N3.frac (568024628747576060131680129316225538935688651254056580064843100164466232455693938830549199407558728915737448967799428705686154918762986660166789) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1018996577580417359352454499596416897219359659510049134272324350983245845487705931975941562978097302523027016072094699513178033268000097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (568024628747576060131680129316225538935688651254056580064843100164466232455693938830549199407558728915737448967799428705686154918762986660166789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanH0) - ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanP6) / (13 : Rat))) = N3.frac (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1018996577580417359352454499596416897219359659510049134272324350983245845487705931975941562978097302523027016072094699513178033268000097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (568024628747576060131680129316225538935688651254056580064843100164466232455693938830549199407558728915737448967799428705686154918762986660166789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16014586545568773765646101078856549552349575783725630810998630734796725325326058638185517979659912413941395460075476920239039346390481353314605876685987966411821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanH0) + ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanP6) / (13 : Rat))) = N3.frac (16014586545568773765646101078856549552349575783725630810998630734796725325326058638185517979659912413941395460075476920239039346390481353314605876685987966411821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57147633115 : Int) * 1099511627776 - (114295266229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G035082P07AtanUp - q11EdgeS001G035082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16014586545568773765646101078856549552349575783725630810998630734796725325326058638185517979659912413941395460075476920239039346390481353314605876685987966411821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanH0) + ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P07AtanUp - q11EdgeS001G035082P07AtanDown)) = N3.frac (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P07AtanSeries.lo = N3.frac (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f2080394803cafd
  have hBridge52 : q11EdgeS001G035082P07AtanSeries.hi = N3.frac (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b693bafe5856ce42
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanH0) - ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanP6) / (13 : Rat))) = q11EdgeS001G035082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanH0) + ((q11EdgeS001G035082P07AtanDown * q11EdgeS001G035082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P07AtanUp - q11EdgeS001G035082P07AtanDown)) = q11EdgeS001G035082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c0c2993d6618901 : q11EdgeS001G035082P07AtanShifted.lo = N3.frac (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_609ede594f6c1bb7 : q11EdgeS001G035082P07AtanShifted.hi = N3.frac (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanShifted_exact : atanS q11EdgeS001G035082P07AtanReduced = q11EdgeS001G035082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P07AtanReduced q11EdgeS001G035082P07AtanRatio q11EdgeS001G035082P07AtanIndex q11EdgeS001G035082P07AtanSeries q11EdgeS001G035082P07AtanShifted
    q11EdgeS001G035082P07AtanIndex_exact q11EdgeS001G035082P07AtanRatio_exact q11EdgeS001G035082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P07AtanSeries.lo = N3.frac (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f2080394803cafd
  have hBridge5 : q11EdgeS001G035082P07AtanSeries.hi = N3.frac (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b693bafe5856ce42
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P07AtanSeries.lo) = N3.frac (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P07AtanSeries.hi) = N3.frac (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P07AtanShifted.lo = N3.frac (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c0c2993d6618901
  have hBridge17 : q11EdgeS001G035082P07AtanShifted.hi = N3.frac (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_609ede594f6c1bb7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P07AtanSeries.lo) = q11EdgeS001G035082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P07AtanSeries.hi) = q11EdgeS001G035082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f5d73444e5a37de7 : q11EdgeS001G035082P07AtanPositive.lo = N3.frac (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f4092c428340aaa : q11EdgeS001G035082P07AtanPositive.hi = N3.frac (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G035082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P07AtanPositive_exact : atanP q11EdgeS001G035082P07AtanMagnitude = q11EdgeS001G035082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P07AtanMagnitude q11EdgeS001G035082P07AtanReduced q11EdgeS001G035082P07AtanShifted q11EdgeS001G035082P07AtanPositive
    q11EdgeS001G035082P07AtanReduced_exact q11EdgeS001G035082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P07AtanMagnitude = N3.frac (798196425602935751963) (82973268006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82973268006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82973268006249999999 rfl
  have hInt7 : (1 : Int) * 82973268006250000000 < (798196425602935751963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715223157596685751962 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P07AtanShifted.lo = N3.frac (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c0c2993d6618901
  have hBridge24 : q11EdgeS001G035082P07AtanShifted.hi = N3.frac (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_609ede594f6c1bb7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16014586545709392929095084948919133599565608959968076414334974360287176050572383508160654322018231602353890455916371324351403107718806807379079417497609807389741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P07AtanShifted.hi) = N3.frac (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16014586545564837354968880376759837009053414340740806488645440122696875962641918887194600020663816707989501078084090859717692496349550948261018849188433010564051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P07AtanShifted.lo) = N3.frac (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P07AtanPositive.lo = N3.frac (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5d73444e5a37de7
  have hBridge46 : q11EdgeS001G035082P07AtanPositive.hi = N3.frac (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f4092c428340aaa
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P07AtanShifted.hi) = q11EdgeS001G035082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P07AtanShifted.lo) = q11EdgeS001G035082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P07AtanValue_exact : atanI q11EdgeS001G035082P07AtanArgument = q11EdgeS001G035082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P07AtanArgument q11EdgeS001G035082P07AtanMagnitude q11EdgeS001G035082P07AtanPositive q11EdgeS001G035082P07AtanValue
    q11EdgeS001G035082P07AtanMagnitude_exact q11EdgeS001G035082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P07AtanArgument = N3.frac (798196425602935751963) (82973268006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82973268006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82973268006249999999 rfl
  have hInt7 : (0 : Int) * 82973268006250000000 ≤ (798196425602935751963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798196425602935751963 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P07AtanPositive.lo = N3.frac (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5d73444e5a37de7
  have hBridge10 : q11EdgeS001G035082P07AtanPositive.hi = N3.frac (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f4092c428340aaa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1613222595078 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 950924944351001839112029363465928951234998800839838210302588518159207870807689807000185208508169119973498349638492545929348390374277354481053715859765868480112748749737951232 rfl
  have hInt13 : (4326820598161936709582105075271735132678351601849494205652283059109563560487583040098124724962908538672848624020745787408668556033711120783937702761933739267582844389544436807 : Int) * 1099511627776 < ((1613222595078 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1998072654302632371582853234406055124996974018440358858542908675358599066373281499494152817668237935203735464092026322042855436047910796120689954645502969919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P07AtanPositive.lo) = N3.frac (1613222595078) 1099511627776 := root129_rdn_cert (1613222595078 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1613222595080 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1033477475808835087563140884548301142317306000179062731279608203718781122972763508153759917274136206237472038408583432058677096229672080944156681879702464185878453218101428223 rfl
  have hInt17 : (4326820598164693888363600486165380512260577285499774649213251239200042230004068228339388806595423176363088361061575799076036327034302951938642101263955431302819841855840312249 : Int) * 1099511627776 ≤ (1613222595080 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1915520122844799123131741713323682933914666819101134337565888989799025814208207798340578108902270848939761775321935435913526730192516069657586988625566374214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G035082P07AtanPositive.hi) = N3.frac (1613222595080) 1099511627776 := root129_rup_cert (1613222595080 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P07AtanValue.lo = N3.frac (806611297539) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G035082P07AtanValue.hi = N3.frac (201652824385) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613222595078 : Int) * 549755813888 = (806611297539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P07AtanPositive.lo) = q11EdgeS001G035082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613222595080 : Int) * 137438953472 = (201652824385 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P07AtanPositive.hi) = q11EdgeS001G035082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P07 : EV := ⟨⟨((-840902101251 : Rat) / 1099511627776), ((-840902101249 : Rat) / 1099511627776)⟩, ⟨((16947720691 : Rat) / 68719476736), ((271163531057 : Rat) / 1099511627776)⟩, ⟨((806611297539 : Rat) / 549755813888), ((201652824385 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G035082P07AtU_exact : edge q11EdgeS001G035082P07U q11EdgeS001G035082Y = q11EdgeS001G035082P07 := by
  refine q11Edge082_exact q11EdgeS001G035082P07U q11EdgeS001G035082Y q11EdgeS001G035082P07LogArgument q11EdgeS001G035082P07AtanArgument q11EdgeS001G035082P07LogValue q11EdgeS001G035082P07AtanValue q11EdgeS001G035082P07
    q11EdgeS001G035082P07LogArgument_exact q11EdgeS001G035082P07AtanArgument_exact q11EdgeS001G035082P07LogValue_exact q11EdgeS001G035082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P07U = N3.frac (798196425602935751963) (627100513172101825625) := rfl
  have hBridge5 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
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
  have hInt17 : 0 < (627100513172101825625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627100513172101825624 rfl
  have hInt18 : (0 : Int) * 627100513172101825625 ≤ (798196425602935751963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798196425602935751963 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P07LogValue.lo = N3.frac (16947720691) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G035082P07LogValue.hi = N3.frac (271163531057) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (16947720691 : Int) * (68719476736 : Int) = (16947720691 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.lo) = N3.frac (16947720691) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271163531057 : Int) * (1099511627776 : Int) = (271163531057 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.hi) = N3.frac (271163531057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P07AtanValue.lo = N3.frac (806611297539) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G035082P07AtanValue.hi = N3.frac (201652824385) (137438953472) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((16947720691 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-51771756045 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.lo) - (1 : Rat)) = N3.frac (-51771756045) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627100513172101825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8618803825212782594052063232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (798196425602935751963 : Int) * (-51771756045 : Int) * (8618803825212782594052063232000 : Int) = (-8264806124461236357287413173267 : Int) * 627100513172101825625 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.lo) - (1 : Rat))) = N3.frac (-8264806124461236357287413173267) (8618803825212782594052063232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (806611297539 : Int) * (4309401912606391297026031616 : Int) = (836589692094656350770234375 : Int) * 1003360821075362921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P07AtanValue.lo) = N3.frac (836589692094656350770234375) (4309401912606391297026031616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8618803825212782594052063232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8618803825212782594052063232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8264806124461236357287413173267 : Int) * 4309401912606391297026031616 + (836589692094656350770234375 : Int) * 8618803825212782594052063232000) * (8618803825212782594052063232000 : Int) = (-6591626740271923655746944423267 : Int) * 8618803825212782594052063232000 * 4309401912606391297026031616 := rfl
  have hBridge57 : ((q11EdgeS001G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P07AtanValue.lo)) = N3.frac (-6591626740271923655746944423267) (8618803825212782594052063232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271163531057 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828348096719 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.hi) - (1 : Rat)) = N3.frac (-828348096719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627100513172101825625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (798196425602935751963 : Int) * (-828348096719 : Int) * (689504306017022607524165058560000 : Int) = (-661184489956100712157390118109397 : Int) * 627100513172101825625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.hi) - (1 : Rat))) = N3.frac (-661184489956100712157390118109397) (689504306017022607524165058560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077350478151597824256507904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (201652824385 : Int) * (1077350478151597824256507904 : Int) = (209147423023923379155078125 : Int) * 1003360821075362921 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P07AtanValue.hi) = N3.frac (209147423023923379155078125) (1077350478151597824256507904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077350478151597824256507904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-661184489956100712157390118109397 : Int) * 1077350478151597824256507904 + (209147423023923379155078125 : Int) * 689504306017022607524165058560000) * (689504306017022607524165058560000 : Int) = (-527330139220789749498140118109397 : Int) * 689504306017022607524165058560000 * 1077350478151597824256507904 := rfl
  have hBridge77 : ((q11EdgeS001G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P07AtanValue.hi)) = N3.frac (-527330139220789749498140118109397) (689504306017022607524165058560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8618803825212782594052063232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-840902101251 : Int) * 8618803825212782594052063232000 ≤ (-6591626740271923655746944423267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3393863921894986316213605367808 rfl
  have hInt80 : (-6591626740271923655746944423267 : Int) * 1099511627776 < ((-840902101251 : Int)+1) * 8618803825212782594052063232000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5224939903317796277838457864191 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P07AtanValue.lo))) = N3.frac (-840902101251) 1099511627776 := root129_rdn_cert (-840902101251 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689504306017022607524165058560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-840902101249 : Int)-1) * 689504306017022607524165058560000 < (-527330139220789749498140118109397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642091204869137547941308088188927 rfl
  have hInt84 : (-527330139220789749498140118109397 : Int) * 1099511627776 ≤ (-840902101249 : Int) * 689504306017022607524165058560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47413101147885059582856970371072 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P07AtanValue.hi))) = N3.frac (-840902101249) 1099511627776 := root129_rup_cert (-840902101249 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P07.g.lo = N3.frac (-840902101251) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-840902101251 : Int) * 1099511627776 = (-840902101251 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P07AtanValue.lo))) = q11EdgeS001G035082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P07.g.hi = N3.frac (-840902101249) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-840902101249 : Int) * 1099511627776 = (-840902101249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P07AtanValue.hi))) = q11EdgeS001G035082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P07.l.lo = N3.frac (16947720691) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16947720691 : Int) * 68719476736 = (16947720691 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.lo) = q11EdgeS001G035082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P07.l.hi = N3.frac (271163531057) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271163531057 : Int) * 1099511627776 = (271163531057 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P07LogValue.hi) = q11EdgeS001G035082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P07.a.lo = N3.frac (806611297539) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (806611297539 : Int) * 549755813888 = (806611297539 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G035082P07AtanValue.lo = q11EdgeS001G035082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P07.a.hi = N3.frac (201652824385) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (201652824385 : Int) * 137438953472 = (201652824385 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G035082P07AtanValue.hi = q11EdgeS001G035082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P07_exact : edge (q11EdgeS001G035082X - pinnedEdge 7) q11EdgeS001G035082Y = q11EdgeS001G035082P07 := by
  rw [q11EdgeS001G035082P07U_exact]
  exact q11EdgeS001G035082P07AtU_exact

end Li2Lean.P0.Q11Data
end
