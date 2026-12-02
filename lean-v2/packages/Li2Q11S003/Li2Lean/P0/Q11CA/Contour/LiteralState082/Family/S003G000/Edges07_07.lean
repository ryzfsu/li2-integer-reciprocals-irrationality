/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G000.Coordinates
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
def q11EdgeS003G000082P07U : Rat := ((794028157458009000803 : Rat) / 630369230349742000625)
def q11EdgeS003G000082P07LogArgument : Rat := ((648078702884337000727284027458562454644809 : Rat) / 397365366571726091387601004501177500390625)
def q11EdgeS003G000082P07AtanArgument : Rat := ((794028157458009000803 : Rat) / 132657408568750000000)
theorem q11EdgeS003G000082P07U_exact : q11EdgeS003G000082X - pinnedEdge 7 = q11EdgeS003G000082P07U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630369230349742000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (36 : Int) * 5042953842797936005000) * (630369230349742000625 : Int) = (794028157458009000803 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 7) = N3.frac (794028157458009000803) (630369230349742000625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P07U = N3.frac (794028157458009000803) (630369230349742000625) := rfl
  have hInt9 : (630369230349742000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630369230349742000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (794028157458009000803 : Int) * 630369230349742000625 = (794028157458009000803 : Int) * 630369230349742000625 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 7) = q11EdgeS003G000082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P07LogArgument_exact : q11EdgeS003G000082P07U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P07LogArgument := by
  have hBridge1 : q11EdgeS003G000082P07U = N3.frac (794028157458009000803) (630369230349742000625) := rfl
  have hInt2 : (630369230349742000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630369230349742000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (794028157458009000803 : Int) * (794028157458009000803 : Int) * (397365366571726091387601004501177500390625 : Int) = (630480714836160734803807464958562454644809 : Int) * 630369230349742000625 * 630369230349742000625 := rfl
  have hBridge6 : (q11EdgeS003G000082P07U * q11EdgeS003G000082P07U) = N3.frac (630480714836160734803807464958562454644809) (397365366571726091387601004501177500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07U ^ 2) = (q11EdgeS003G000082P07U * q11EdgeS003G000082P07U) := pow_two q11EdgeS003G000082P07U
  have hBridge8 : (q11EdgeS003G000082P07U ^ 2) = N3.frac (630480714836160734803807464958562454644809) (397365366571726091387601004501177500390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt10 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212251853710000000 : Int) * (212251853710000000 : Int) * (1017255338423618793952258571523014401 : Int) = (45050849403331240764100000000000000 : Int) * 1008590768559587201 * 1008590768559587201 := rfl
  have hBridge14 : (q11EdgeS003G000082Y * q11EdgeS003G000082Y) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G000082Y ^ 2) = (q11EdgeS003G000082Y * q11EdgeS003G000082Y) := pow_two q11EdgeS003G000082Y
  have hBridge16 : (q11EdgeS003G000082Y ^ 2) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := hBridge15.trans hBridge14
  have hInt17 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((630480714836160734803807464958562454644809 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 397365366571726091387601004501177500390625) * (397365366571726091387601004501177500390625 : Int) = (648078702884337000727284027458562454644809 : Int) * 397365366571726091387601004501177500390625 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P07U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (648078702884337000727284027458562454644809) (397365366571726091387601004501177500390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P07LogArgument = N3.frac (648078702884337000727284027458562454644809) (397365366571726091387601004501177500390625) := rfl
  have hInt23 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (648078702884337000727284027458562454644809 : Int) * 397365366571726091387601004501177500390625 = (648078702884337000727284027458562454644809 : Int) * 397365366571726091387601004501177500390625 := rfl
  have hBridge26 : ((q11EdgeS003G000082P07U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P07AtanArgument_exact : q11EdgeS003G000082P07U / q11EdgeS003G000082Y = q11EdgeS003G000082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P07U = N3.frac (794028157458009000803) (630369230349742000625) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (630369230349742000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132657408568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (794028157458009000803 : Int) * 1008590768559587201 * (132657408568750000000 : Int) = (794028157458009000803 : Int) * 630369230349742000625 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P07U / q11EdgeS003G000082Y) = N3.frac (794028157458009000803) (132657408568750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P07AtanArgument = N3.frac (794028157458009000803) (132657408568750000000) := rfl
  have hInt10 : (132657408568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132657408568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794028157458009000803 : Int) * 132657408568750000000 = (794028157458009000803 : Int) * 132657408568750000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P07U / q11EdgeS003G000082Y) = q11EdgeS003G000082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P07LogK : Int := 1
def q11EdgeS003G000082P07LogDown : Rat := ((896618237873 : Rat) / 1099511627776)
def q11EdgeS003G000082P07LogUp : Rat := ((448309118937 : Rat) / 549755813888)
def q11EdgeS003G000082P07LogY : Rat := ((-202893389903 : Rat) / 1996129865649)
theorem q11EdgeS003G000082P07LogK_exact : logRed q11EdgeS003G000082P07LogArgument = q11EdgeS003G000082P07LogK := by
  have hBridge1 : q11EdgeS003G000082P07LogArgument = N3.frac (648078702884337000727284027458562454644809) (397365366571726091387601004501177500390625) := rfl
  have hInt2 : (397365366571726091387601004501177500390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (117726173261372794658321352550146013921214 : Int) * 648078702884337000727284027458562454644809 + (-192004215971337015169326879612443289503181 : Int) * 397365366571726091387601004501177500390625 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P07LogArgument.num = (648078702884337000727284027458562454644809 : Int) ∧ q11EdgeS003G000082P07LogArgument.den = (397365366571726091387601004501177500390625 : Nat) := N3.canonical hInt2 (117726173261372794658321352550146013921214) (-192004215971337015169326879612443289503181) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 648078702884337000727284027458562454644809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (648078702884337000727284027458562454644809 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 648078702884337000727284027458562454644809 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397365366571726091387601004501177500390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397365366571726091387601004501177500390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397365366571726091387601004501177500390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (648078702884337000727284027458562454644809 : Int) * 1 * (397365366571726091387601004501177500390625 : Int) = (648078702884337000727284027458562454644809 : Int) * 397365366571726091387601004501177500390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P07LogArgument / pow2z (0 : Int)) = N3.frac (648078702884337000727284027458562454644809) (397365366571726091387601004501177500390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (397365366571726091387601004501177500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397365366571726091387601004501177500390624 rfl
  have hInt41 : (4 : Int) * 397365366571726091387601004501177500390625 < (648078702884337000727284027458562454644809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354774642366106636631448064370977362371926 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G000082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 648078702884337000727284027458562454644809 : Int) - (Nat.log2 397365366571726091387601004501177500390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G000082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G000082P07LogDown_exact : rdn (q11EdgeS003G000082P07LogArgument / pow2z q11EdgeS003G000082P07LogK) = q11EdgeS003G000082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogArgument = N3.frac (648078702884337000727284027458562454644809) (397365366571726091387601004501177500390625) := rfl
  have hInt10 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794730733143452182775202009002355000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648078702884337000727284027458562454644809 : Int) * 1 * (794730733143452182775202009002355000781250 : Int) = (648078702884337000727284027458562454644809 : Int) * 397365366571726091387601004501177500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P07LogArgument / pow2z q11EdgeS003G000082P07LogK) = N3.frac (648078702884337000727284027458562454644809) (794730733143452182775202009002355000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794730733143452182775202009002355000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896618237873 : Int) * 794730733143452182775202009002355000781250 ≤ (648078702884337000727284027458562454644809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716547676264608693148061387798202160333534 rfl
  have hInt18 : (648078702884337000727284027458562454644809 : Int) * 1099511627776 < ((896618237873 : Int)+1) * 794730733143452182775202009002355000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78183056878843489627140621204152840447715 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P07LogArgument / pow2z q11EdgeS003G000082P07LogK)) = N3.frac (896618237873) 1099511627776 := root129_rdn_cert (896618237873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P07LogDown = N3.frac (896618237873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896618237873 : Int) * 1099511627776 = (896618237873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P07LogArgument / pow2z q11EdgeS003G000082P07LogK)) = q11EdgeS003G000082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P07LogUp_exact : rup (q11EdgeS003G000082P07LogArgument / pow2z q11EdgeS003G000082P07LogK) = q11EdgeS003G000082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G000082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogArgument = N3.frac (648078702884337000727284027458562454644809) (397365366571726091387601004501177500390625) := rfl
  have hInt10 : (397365366571726091387601004501177500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794730733143452182775202009002355000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648078702884337000727284027458562454644809 : Int) * 1 * (794730733143452182775202009002355000781250 : Int) = (648078702884337000727284027458562454644809 : Int) * 397365366571726091387601004501177500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P07LogArgument / pow2z q11EdgeS003G000082P07LogK) = N3.frac (648078702884337000727284027458562454644809) (794730733143452182775202009002355000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794730733143452182775202009002355000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896618237874 : Int)-1) * 794730733143452182775202009002355000781250 < (648078702884337000727284027458562454644809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716547676264608693148061387798202160333533 rfl
  have hInt18 : (648078702884337000727284027458562454644809 : Int) * 1099511627776 ≤ (896618237874 : Int) * 794730733143452182775202009002355000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78183056878843489627140621204152840447716 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P07LogArgument / pow2z q11EdgeS003G000082P07LogK)) = N3.frac (896618237874) 1099511627776 := root129_rup_cert (896618237874 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P07LogUp = N3.frac (448309118937) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896618237874 : Int) * 549755813888 = (448309118937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P07LogArgument / pow2z q11EdgeS003G000082P07LogK)) = q11EdgeS003G000082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P07LogY_exact : logCoordinate q11EdgeS003G000082P07LogDown = q11EdgeS003G000082P07LogY := by
  have hBridge1 : q11EdgeS003G000082P07LogDown = N3.frac (896618237873) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((896618237873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-202893389903 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P07LogDown - (1 : Rat)) = N3.frac (-202893389903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((896618237873 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1996129865649 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P07LogDown + (1 : Rat)) = N3.frac (1996129865649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-202893389903 : Int) * 1099511627776 * (1996129865649 : Int) = (-202893389903 : Int) * 1099511627776 * (1996129865649 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P07LogDown - (1 : Rat)) / (q11EdgeS003G000082P07LogDown + (1 : Rat))) = N3.frac (-202893389903) (1996129865649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P07LogDown = ((q11EdgeS003G000082P07LogDown - (1 : Rat)) / (q11EdgeS003G000082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P07LogDown = N3.frac (-202893389903) (1996129865649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt23 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-202893389903 : Int) * 1996129865649 = (-202893389903 : Int) * 1996129865649 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P07LogDown = q11EdgeS003G000082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P07LogH0 : Rat := ((129339077313646734490007338149832532911569197676286471550579780655351437581023947363099879879130300297365432363176008650097284 : Rat) / 128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795)
def q11EdgeS003G000082P07LogH1 : Rat := ((10850063260265177331462206447852043494929278509619665591336203021740916723793504446425413152121548121 : Rat) / 32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795)
def q11EdgeS003G000082P07LogH2 : Rat := ((1635765852236458167788081497146865474128972777680123441568847987060905111584 : Rat) / 8118433354951189054253487638904914295005820245857409691988308727953264678795)
def q11EdgeS003G000082P07LogH3 : Rat := ((58685619960994162114699457364206168756829383010685 : Rat) / 407497210833961866457686317370359751047734870774959)
def q11EdgeS003G000082P07LogH4 : Rat := ((1637050755366363693823996 : Rat) / 14609959615298280897367737)
def q11EdgeS003G000082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P07LogP1 : Rat := ((41165727666330782349409 : Rat) / 3984534440535894790191201)
def q11EdgeS003G000082P07LogP2 : Rat := ((1694617134298511599781090517061468537762649281 : Rat) / 15876514707816696095754012365078951339522137822401)
def q11EdgeS003G000082P07LogP3 : Rat := ((69760147449230425902762365983954968658890140410105573111577264624929 : Rat) / 63260519648970304318858345238220111389655742175512283314194613464570893601)
def q11EdgeS003G000082P07LogP4 : Rat := ((2871727231858099699462682454038433790622636898465554219579322519506614794675977719809816961 : Rat) / 252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801)
def q11EdgeS003G000082P07LogP5 : Rat := ((118216741158656488064973058723877150239011689926280747711172724934601999093836744799273856384886573001021836526049 : Rat) / 1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001)
def q11EdgeS003G000082P07LogP6 : Rat := ((4866478172138370297506596270994265014984295043657260829217019783886180468108530380609456813990432510792277698127761239815432419048255041 : Rat) / 4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201)
theorem q11EdgeS003G000082P07LogH6_exact : hsum (q11EdgeS003G000082P07LogY ^ 2) 6 0 = q11EdgeS003G000082P07LogH6 := by
  have hBridge1 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt2 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge6 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge8 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P07LogH5_exact : hsum (q11EdgeS003G000082P07LogY ^ 2) 5 1 = q11EdgeS003G000082P07LogH5 := by
  have hBridge1 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt2 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge6 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge8 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41165727666330782349409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3984534440535894790191201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH6)) = q11EdgeS003G000082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 5 0 q11EdgeS003G000082P07LogH6 q11EdgeS003G000082P07LogH5 q11EdgeS003G000082P07LogH6_exact hBridge32
theorem q11EdgeS003G000082P07LogH4_exact : hsum (q11EdgeS003G000082P07LogY ^ 2) 4 2 = q11EdgeS003G000082P07LogH4 := by
  have hBridge1 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt2 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge6 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge8 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogH4 = N3.frac (1637050755366363693823996) (14609959615298280897367737) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43829878845894842692103211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41165727666330782349409 : Int) * (1 : Int) * (43829878845894842692103211 : Int) = (41165727666330782349409 : Int) * 3984534440535894790191201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH5) = N3.frac (41165727666330782349409) (43829878845894842692103211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43829878845894842692103211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14609959615298280897367737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43829878845894842692103211 + (41165727666330782349409 : Int) * 9) * (14609959615298280897367737 : Int) = (1637050755366363693823996 : Int) * 9 * 43829878845894842692103211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH5)) = N3.frac (1637050755366363693823996) (14609959615298280897367737) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14609959615298280897367737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14609959615298280897367737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1637050755366363693823996 : Int) * 14609959615298280897367737 = (1637050755366363693823996 : Int) * 14609959615298280897367737 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH5)) = q11EdgeS003G000082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 4 1 q11EdgeS003G000082P07LogH5 q11EdgeS003G000082P07LogH4 q11EdgeS003G000082P07LogH5_exact hBridge32
theorem q11EdgeS003G000082P07LogH3_exact : hsum (q11EdgeS003G000082P07LogY ^ 2) 3 3 = q11EdgeS003G000082P07LogH3 := by
  have hBridge1 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt2 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge6 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge8 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogH3 = N3.frac (58685619960994162114699457364206168756829383010685) (407497210833961866457686317370359751047734870774959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P07LogH4 = N3.frac (1637050755366363693823996) (14609959615298280897367737) := rfl
  have hInt19 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14609959615298280897367737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58213887261994552351098045338622821578247838682137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41165727666330782349409 : Int) * (1637050755366363693823996 : Int) * (58213887261994552351098045338622821578247838682137 : Int) = (67390385571372823371630289369049596940220618364 : Int) * 3984534440535894790191201 * 14609959615298280897367737 := rfl
  have hBridge23 : ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH4) = N3.frac (67390385571372823371630289369049596940220618364) (58213887261994552351098045338622821578247838682137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58213887261994552351098045338622821578247838682137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (407497210833961866457686317370359751047734870774959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58213887261994552351098045338622821578247838682137 + (67390385571372823371630289369049596940220618364 : Int) * 7) * (407497210833961866457686317370359751047734870774959 : Int) = (58685619960994162114699457364206168756829383010685 : Int) * 7 * 58213887261994552351098045338622821578247838682137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH4)) = N3.frac (58685619960994162114699457364206168756829383010685) (407497210833961866457686317370359751047734870774959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (407497210833961866457686317370359751047734870774959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (407497210833961866457686317370359751047734870774959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58685619960994162114699457364206168756829383010685 : Int) * 407497210833961866457686317370359751047734870774959 = (58685619960994162114699457364206168756829383010685 : Int) * 407497210833961866457686317370359751047734870774959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH4)) = q11EdgeS003G000082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 3 2 q11EdgeS003G000082P07LogH4 q11EdgeS003G000082P07LogH3 q11EdgeS003G000082P07LogH4_exact hBridge32
theorem q11EdgeS003G000082P07LogH2_exact : hsum (q11EdgeS003G000082P07LogY ^ 2) 2 4 = q11EdgeS003G000082P07LogH2 := by
  have hBridge1 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt2 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge6 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge8 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogH2 = N3.frac (1635765852236458167788081497146865474128972777680123441568847987060905111584) (8118433354951189054253487638904914295005820245857409691988308727953264678795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P07LogH3 = N3.frac (58685619960994162114699457364206168756829383010685) (407497210833961866457686317370359751047734870774959) := rfl
  have hInt19 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (407497210833961866457686317370359751047734870774959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1623686670990237810850697527780982859001164049171481938397661745590652935759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41165727666330782349409 : Int) * (58685619960994162114699457364206168756829383010685 : Int) * (1623686670990237810850697527780982859001164049171481938397661745590652935759 : Int) = (2415836249244071387476793873176523025561745701728300634237248294050435165 : Int) * 3984534440535894790191201 * 407497210833961866457686317370359751047734870774959 := rfl
  have hBridge23 : ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH3) = N3.frac (2415836249244071387476793873176523025561745701728300634237248294050435165) (1623686670990237810850697527780982859001164049171481938397661745590652935759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1623686670990237810850697527780982859001164049171481938397661745590652935759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8118433354951189054253487638904914295005820245857409691988308727953264678795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1623686670990237810850697527780982859001164049171481938397661745590652935759 + (2415836249244071387476793873176523025561745701728300634237248294050435165 : Int) * 5) * (8118433354951189054253487638904914295005820245857409691988308727953264678795 : Int) = (1635765852236458167788081497146865474128972777680123441568847987060905111584 : Int) * 5 * 1623686670990237810850697527780982859001164049171481938397661745590652935759 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH3)) = N3.frac (1635765852236458167788081497146865474128972777680123441568847987060905111584) (8118433354951189054253487638904914295005820245857409691988308727953264678795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8118433354951189054253487638904914295005820245857409691988308727953264678795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8118433354951189054253487638904914295005820245857409691988308727953264678795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1635765852236458167788081497146865474128972777680123441568847987060905111584 : Int) * 8118433354951189054253487638904914295005820245857409691988308727953264678795 = (1635765852236458167788081497146865474128972777680123441568847987060905111584 : Int) * 8118433354951189054253487638904914295005820245857409691988308727953264678795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH3)) = q11EdgeS003G000082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 2 3 q11EdgeS003G000082P07LogH3 q11EdgeS003G000082P07LogH2 q11EdgeS003G000082P07LogH3_exact hBridge32
theorem q11EdgeS003G000082P07LogH1_exact : hsum (q11EdgeS003G000082P07LogY ^ 2) 1 5 = q11EdgeS003G000082P07LogH1 := by
  have hBridge1 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt2 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge6 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge8 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogH1 = N3.frac (10850063260265177331462206447852043494929278509619665591336203021740916723793504446425413152121548121) (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P07LogH2 = N3.frac (1635765852236458167788081497146865474128972777680123441568847987060905111584) (8118433354951189054253487638904914295005820245857409691988308727953264678795) := rfl
  have hInt19 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8118433354951189054253487638904914295005820245857409691988308727953264678795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41165727666330782349409 : Int) * (1635765852236458167788081497146865474128972777680123441568847987060905111584 : Int) * (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 : Int) = (67337491599049516443251287281907309235986264218159973180162695893384789848919872508527772821453856 : Int) * 3984534440535894790191201 * 8118433354951189054253487638904914295005820245857409691988308727953264678795 := rfl
  have hBridge23 : ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH2) = N3.frac (67337491599049516443251287281907309235986264218159973180162695893384789848919872508527772821453856) (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 + (67337491599049516443251287281907309235986264218159973180162695893384789848919872508527772821453856 : Int) * 3) * (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 : Int) = (10850063260265177331462206447852043494929278509619665591336203021740916723793504446425413152121548121 : Int) * 3 * 32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH2)) = N3.frac (10850063260265177331462206447852043494929278509619665591336203021740916723793504446425413152121548121) (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10850063260265177331462206447852043494929278509619665591336203021740916723793504446425413152121548121 : Int) * 32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 = (10850063260265177331462206447852043494929278509619665591336203021740916723793504446425413152121548121 : Int) * 32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH2)) = q11EdgeS003G000082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 1 4 q11EdgeS003G000082P07LogH2 q11EdgeS003G000082P07LogH1 q11EdgeS003G000082P07LogH2_exact hBridge32
theorem q11EdgeS003G000082P07LogH0_exact : hsum (q11EdgeS003G000082P07LogY ^ 2) 0 6 = q11EdgeS003G000082P07LogH0 := by
  have hBridge1 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt2 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge6 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge8 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P07LogH0 = N3.frac (129339077313646734490007338149832532911569197676286471550579780655351437581023947363099879879130300297365432363176008650097284) (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P07LogH1 = N3.frac (10850063260265177331462206447852043494929278509619665591336203021740916723793504446425413152121548121) (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795) := rfl
  have hInt19 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41165727666330782349409 : Int) * (10850063260265177331462206447852043494929278509619665591336203021740916723793504446425413152121548121 : Int) * (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 : Int) = (446650749334537378386636593797797530955957018445743877094650269630803961571997212000510479533532366213742269586198629410489 : Int) * 3984534440535894790191201 * 32348177305998383445056865481710408557079876736204516854468120977542595801833753721750656137900282795 := rfl
  have hBridge23 : ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH1) = N3.frac (446650749334537378386636593797797530955957018445743877094650269630803961571997212000510479533532366213742269586198629410489) (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 + (446650749334537378386636593797797530955957018445743877094650269630803961571997212000510479533532366213742269586198629410489 : Int) * 1) * (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 : Int) = (129339077313646734490007338149832532911569197676286471550579780655351437581023947363099879879130300297365432363176008650097284 : Int) * 1 * 128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH1)) = N3.frac (129339077313646734490007338149832532911569197676286471550579780655351437581023947363099879879130300297365432363176008650097284) (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129339077313646734490007338149832532911569197676286471550579780655351437581023947363099879879130300297365432363176008650097284 : Int) * 128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 = (129339077313646734490007338149832532911569197676286471550579780655351437581023947363099879879130300297365432363176008650097284 : Int) * 128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P07LogY ^ 2) * q11EdgeS003G000082P07LogH1)) = q11EdgeS003G000082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 0 5 q11EdgeS003G000082P07LogH1 q11EdgeS003G000082P07LogH0 q11EdgeS003G000082P07LogH1_exact hBridge32
theorem q11EdgeS003G000082P07LogP0_exact : (q11EdgeS003G000082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P07LogP0 := by
  have hBridge1 : q11EdgeS003G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P07LogP1_exact : (q11EdgeS003G000082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P07LogP1 := by
  have hBridge1 : q11EdgeS003G000082P07LogP1 = N3.frac (41165727666330782349409) (3984534440535894790191201) := rfl
  have hBridge2 : q11EdgeS003G000082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt4 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge8 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge10 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (41165727666330782349409 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1 * 3984534440535894790191201 := rfl
  have hBridge15 : (q11EdgeS003G000082P07LogP0 * (q11EdgeS003G000082P07LogY ^ 2)) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41165727666330782349409 : Int) * 3984534440535894790191201 = (41165727666330782349409 : Int) * 3984534440535894790191201 := rfl
  have hBridge19 : (q11EdgeS003G000082P07LogP0 * (q11EdgeS003G000082P07LogY ^ 2)) = q11EdgeS003G000082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 0 q11EdgeS003G000082P07LogP0 q11EdgeS003G000082P07LogP1 q11EdgeS003G000082P07LogP0_exact hBridge19
theorem q11EdgeS003G000082P07LogP2_exact : (q11EdgeS003G000082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P07LogP2 := by
  have hBridge1 : q11EdgeS003G000082P07LogP2 = N3.frac (1694617134298511599781090517061468537762649281) (15876514707816696095754012365078951339522137822401) := rfl
  have hBridge2 : q11EdgeS003G000082P07LogP1 = N3.frac (41165727666330782349409) (3984534440535894790191201) := rfl
  have hBridge3 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt4 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge8 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge10 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge9.trans hBridge8
  have hInt11 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15876514707816696095754012365078951339522137822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41165727666330782349409 : Int) * (41165727666330782349409 : Int) * (15876514707816696095754012365078951339522137822401 : Int) = (1694617134298511599781090517061468537762649281 : Int) * 3984534440535894790191201 * 3984534440535894790191201 := rfl
  have hBridge15 : (q11EdgeS003G000082P07LogP1 * (q11EdgeS003G000082P07LogY ^ 2)) = N3.frac (1694617134298511599781090517061468537762649281) (15876514707816696095754012365078951339522137822401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15876514707816696095754012365078951339522137822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15876514707816696095754012365078951339522137822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1694617134298511599781090517061468537762649281 : Int) * 15876514707816696095754012365078951339522137822401 = (1694617134298511599781090517061468537762649281 : Int) * 15876514707816696095754012365078951339522137822401 := rfl
  have hBridge19 : (q11EdgeS003G000082P07LogP1 * (q11EdgeS003G000082P07LogY ^ 2)) = q11EdgeS003G000082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 1 q11EdgeS003G000082P07LogP1 q11EdgeS003G000082P07LogP2 q11EdgeS003G000082P07LogP1_exact hBridge19
theorem q11EdgeS003G000082P07LogP3_exact : (q11EdgeS003G000082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P07LogP3 := by
  have hBridge1 : q11EdgeS003G000082P07LogP3 = N3.frac (69760147449230425902762365983954968658890140410105573111577264624929) (63260519648970304318858345238220111389655742175512283314194613464570893601) := rfl
  have hBridge2 : q11EdgeS003G000082P07LogP2 = N3.frac (1694617134298511599781090517061468537762649281) (15876514707816696095754012365078951339522137822401) := rfl
  have hBridge3 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt4 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge8 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge10 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge9.trans hBridge8
  have hInt11 : (15876514707816696095754012365078951339522137822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63260519648970304318858345238220111389655742175512283314194613464570893601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1694617134298511599781090517061468537762649281 : Int) * (41165727666330782349409 : Int) * (63260519648970304318858345238220111389655742175512283314194613464570893601 : Int) = (69760147449230425902762365983954968658890140410105573111577264624929 : Int) * 15876514707816696095754012365078951339522137822401 * 3984534440535894790191201 := rfl
  have hBridge15 : (q11EdgeS003G000082P07LogP2 * (q11EdgeS003G000082P07LogY ^ 2)) = N3.frac (69760147449230425902762365983954968658890140410105573111577264624929) (63260519648970304318858345238220111389655742175512283314194613464570893601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63260519648970304318858345238220111389655742175512283314194613464570893601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63260519648970304318858345238220111389655742175512283314194613464570893601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69760147449230425902762365983954968658890140410105573111577264624929 : Int) * 63260519648970304318858345238220111389655742175512283314194613464570893601 = (69760147449230425902762365983954968658890140410105573111577264624929 : Int) * 63260519648970304318858345238220111389655742175512283314194613464570893601 := rfl
  have hBridge19 : (q11EdgeS003G000082P07LogP2 * (q11EdgeS003G000082P07LogY ^ 2)) = q11EdgeS003G000082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 2 q11EdgeS003G000082P07LogP2 q11EdgeS003G000082P07LogP3 q11EdgeS003G000082P07LogP2_exact hBridge19
theorem q11EdgeS003G000082P07LogP4_exact : (q11EdgeS003G000082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P07LogP4 := by
  have hBridge1 : q11EdgeS003G000082P07LogP4 = N3.frac (2871727231858099699462682454038433790622636898465554219579322519506614794675977719809816961) (252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801) := rfl
  have hBridge2 : q11EdgeS003G000082P07LogP3 = N3.frac (69760147449230425902762365983954968658890140410105573111577264624929) (63260519648970304318858345238220111389655742175512283314194613464570893601) := rfl
  have hBridge3 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt4 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge8 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge10 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge9.trans hBridge8
  have hInt11 : (63260519648970304318858345238220111389655742175512283314194613464570893601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69760147449230425902762365983954968658890140410105573111577264624929 : Int) * (41165727666330782349409 : Int) * (252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801 : Int) = (2871727231858099699462682454038433790622636898465554219579322519506614794675977719809816961 : Int) * 63260519648970304318858345238220111389655742175512283314194613464570893601 * 3984534440535894790191201 := rfl
  have hBridge15 : (q11EdgeS003G000082P07LogP3 * (q11EdgeS003G000082P07LogY ^ 2)) = N3.frac (2871727231858099699462682454038433790622636898465554219579322519506614794675977719809816961) (252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2871727231858099699462682454038433790622636898465554219579322519506614794675977719809816961 : Int) * 252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801 = (2871727231858099699462682454038433790622636898465554219579322519506614794675977719809816961 : Int) * 252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801 := rfl
  have hBridge19 : (q11EdgeS003G000082P07LogP3 * (q11EdgeS003G000082P07LogY ^ 2)) = q11EdgeS003G000082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 3 q11EdgeS003G000082P07LogP3 q11EdgeS003G000082P07LogP4 q11EdgeS003G000082P07LogP3_exact hBridge19
theorem q11EdgeS003G000082P07LogP5_exact : (q11EdgeS003G000082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P07LogP5 := by
  have hBridge1 : q11EdgeS003G000082P07LogP5 = N3.frac (118216741158656488064973058723877150239011689926280747711172724934601999093836744799273856384886573001021836526049) (1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001) := rfl
  have hBridge2 : q11EdgeS003G000082P07LogP4 = N3.frac (2871727231858099699462682454038433790622636898465554219579322519506614794675977719809816961) (252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801) := rfl
  have hBridge3 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt4 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge8 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge10 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge9.trans hBridge8
  have hInt11 : (252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2871727231858099699462682454038433790622636898465554219579322519506614794675977719809816961 : Int) * (41165727666330782349409 : Int) * (1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001 : Int) = (118216741158656488064973058723877150239011689926280747711172724934601999093836744799273856384886573001021836526049 : Int) * 252063719267519871000443107649691495249973065476918313151699643980851395858444834195459658217404801 * 3984534440535894790191201 := rfl
  have hBridge15 : (q11EdgeS003G000082P07LogP4 * (q11EdgeS003G000082P07LogY ^ 2)) = N3.frac (118216741158656488064973058723877150239011689926280747711172724934601999093836744799273856384886573001021836526049) (1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118216741158656488064973058723877150239011689926280747711172724934601999093836744799273856384886573001021836526049 : Int) * 1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001 = (118216741158656488064973058723877150239011689926280747711172724934601999093836744799273856384886573001021836526049 : Int) * 1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001 := rfl
  have hBridge19 : (q11EdgeS003G000082P07LogP4 * (q11EdgeS003G000082P07LogY ^ 2)) = q11EdgeS003G000082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 4 q11EdgeS003G000082P07LogP4 q11EdgeS003G000082P07LogP5 q11EdgeS003G000082P07LogP4_exact hBridge19
theorem q11EdgeS003G000082P07LogP6_exact : (q11EdgeS003G000082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P07LogP6 := by
  have hBridge1 : q11EdgeS003G000082P07LogP6 = N3.frac (4866478172138370297506596270994265014984295043657260829217019783886180468108530380609456813990432510792277698127761239815432419048255041) (4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201) := rfl
  have hBridge2 : q11EdgeS003G000082P07LogP5 = N3.frac (118216741158656488064973058723877150239011689926280747711172724934601999093836744799273856384886573001021836526049) (1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001) := rfl
  have hBridge3 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hInt4 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge8 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge10 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge9.trans hBridge8
  have hInt11 : (1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118216741158656488064973058723877150239011689926280747711172724934601999093836744799273856384886573001021836526049 : Int) * (41165727666330782349409 : Int) * (4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201 : Int) = (4866478172138370297506596270994265014984295043657260829217019783886180468108530380609456813990432510792277698127761239815432419048255041 : Int) * 1004356570631004133337304167969101834134648628502655020832351665343277664567158053125449631685169620242740442287712805356001 * 3984534440535894790191201 := rfl
  have hBridge15 : (q11EdgeS003G000082P07LogP5 * (q11EdgeS003G000082P07LogY ^ 2)) = N3.frac (4866478172138370297506596270994265014984295043657260829217019783886180468108530380609456813990432510792277698127761239815432419048255041) (4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4866478172138370297506596270994265014984295043657260829217019783886180468108530380609456813990432510792277698127761239815432419048255041 : Int) * 4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201 = (4866478172138370297506596270994265014984295043657260829217019783886180468108530380609456813990432510792277698127761239815432419048255041 : Int) * 4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201 := rfl
  have hBridge19 : (q11EdgeS003G000082P07LogP5 * (q11EdgeS003G000082P07LogY ^ 2)) = q11EdgeS003G000082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07LogY ^ 2) 5 q11EdgeS003G000082P07LogP5 q11EdgeS003G000082P07LogP6 q11EdgeS003G000082P07LogP5_exact hBridge19
def q11EdgeS003G000082P07LogPositive : QI := ⟨((537832674359 : Rat) / 1099511627776), ((268916337181 : Rat) / 549755813888)⟩
theorem q11EdgeS003G000082P07LogPositive_exact : logPos q11EdgeS003G000082P07LogArgument q11EdgeS003G000082P07LogK = q11EdgeS003G000082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P07LogArgument q11EdgeS003G000082P07LogK q11EdgeS003G000082P07LogDown q11EdgeS003G000082P07LogUp q11EdgeS003G000082P07LogY q11EdgeS003G000082P07LogH0 q11EdgeS003G000082P07LogP6 q11EdgeS003G000082P07LogPositive
    q11EdgeS003G000082P07LogDown_exact q11EdgeS003G000082P07LogUp_exact q11EdgeS003G000082P07LogY_exact q11EdgeS003G000082P07LogH0_exact q11EdgeS003G000082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P07LogDown = N3.frac (896618237873) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P07LogUp = N3.frac (448309118937) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082P07LogY = N3.frac (-202893389903) (1996129865649) := rfl
  have hBridge7 : q11EdgeS003G000082P07LogH0 = N3.frac (129339077313646734490007338149832532911569197676286471550579780655351437581023947363099879879130300297365432363176008650097284) (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795) := rfl
  have hBridge8 : q11EdgeS003G000082P07LogP6 = N3.frac (4866478172138370297506596270994265014984295043657260829217019783886180468108530380609456813990432510792277698127761239815432419048255041) (4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (896618237873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896618237872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1996129865649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996129865648 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-202893389903 : Int) * 1 < (0 : Int) * 1996129865649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202893389902 rfl
  have hBridge16 : q11EdgeS003G000082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082P07LogY) = N3.frac (202893389903) (1996129865649) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-202893389903) (1996129865649))
  have hInt18 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-202893389903 : Int) * (129339077313646734490007338149832532911569197676286471550579780655351437581023947363099879879130300297365432363176008650097284 : Int) * (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 : Int) = (-26242043843091988723683776716565138734181089043699672649435900422214436088618258906321572643048848530774841512136044622459488941493323452 : Int) * 1996129865649 * 128892426564312197111620701556034735380613240657840727673485130385720633619451950151099369399596767931151690093589810020686795 := rfl
  have hBridge22 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0) = N3.frac (-26242043843091988723683776716565138734181089043699672649435900422214436088618258906321572643048848530774841512136044622459488941493323452) (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-26242043843091988723683776716565138734181089043699672649435900422214436088618258906321572643048848530774841512136044622459488941493323452 : Int) * (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 : Int) = (-52484087686183977447367553433130277468362178087399345298871800844428872177236517812643145286097697061549683024272089244918977882986646904 : Int) * 1 * 257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) = N3.frac (-52484087686183977447367553433130277468362178087399345298871800844428872177236517812643145286097697061549683024272089244918977882986646904) (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7988298827607125423159632076188963923493018823856723831680334470843972834973122054186323157155802986877456744960410984946870647759594145642078829989210380798449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202893389903 : Int) * (4866478172138370297506596270994265014984295043657260829217019783886180468108530380609456813990432510792277698127761239815432419048255041 : Int) * (7988298827607125423159632076188963923493018823856723831680334470843972834973122054186323157155802986877456744960410984946870647759594145642078829989210380798449 : Int) = (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023 : Int) * 1996129865649 * 4001893346257757954760296702213576351534827505679657160229019956001379140494061488331911336454250450042060867058423316674315633886858007231662747201 := rfl
  have hBridge32 : ((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) = N3.frac (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023) (7988298827607125423159632076188963923493018823856723831680334470843972834973122054186323157155802986877456744960410984946870647759594145642078829989210380798449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1996129865649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-202893389903 : Int) * (-202893389903 : Int) * (3984534440535894790191201 : Int) = (41165727666330782349409 : Int) * 1996129865649 * 1996129865649 := rfl
  have hBridge37 : (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) = N3.frac (41165727666330782349409) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082P07LogY ^ 2) = (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogY) := pow_two q11EdgeS003G000082P07LogY
  have hBridge39 : (q11EdgeS003G000082P07LogY ^ 2) = N3.frac (41165727666330782349409) (3984534440535894790191201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3984534440535894790191201 - (41165727666330782349409 : Int) * 1) * (3984534440535894790191201 : Int) = (3943368712869564007841792 : Int) * 1 * 3984534440535894790191201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2)) = N3.frac (3943368712869564007841792) (3984534440535894790191201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7988298827607125423159632076188963923493018823856723831680334470843972834973122054186323157155802986877456744960410984946870647759594145642078829989210380798449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3984534440535894790191201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7905768700446192430775831738524077559003270827778470036221558385284587348364264474115440183829889815753026127882059510676341153788272939882459107716400318251008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3943368712869564007841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023 : Int) * 3984534440535894790191201 * (7905768700446192430775831738524077559003270827778470036221558385284587348364264474115440183829889815753026127882059510676341153788272939882459107716400318251008 : Int) = (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023 : Int) * 7988298827607125423159632076188963923493018823856723831680334470843972834973122054186323157155802986877456744960410984946870647759594145642078829989210380798449 * (3943368712869564007841792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))) = N3.frac (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023) (7905768700446192430775831738524077559003270827778470036221558385284587348364264474115440183829889815753026127882059510676341153788272939882459107716400318251008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7905768700446192430775831738524077559003270827778470036221558385284587348364264474115440183829889815753026127882059510676341153788272939882459107716400318251008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023 : Int) * (3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504 : Int) = (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023 : Int) * 1 * 7905768700446192430775831738524077559003270827778470036221558385284587348364264474115440183829889815753026127882059510676341153788272939882459107716400318251008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2)))) = N3.frac (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023) (3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G000082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G000082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G000082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448309118937 : Int) * 1099511627776 - (896618237873 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G000082P07LogUp - q11EdgeS003G000082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896618237873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (896618237873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (896618237873 : Int) = (1 : Int) * 1099511627776 * (896618237873 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082P07LogUp - q11EdgeS003G000082P07LogDown) / q11EdgeS003G000082P07LogDown) = N3.frac (1) (896618237873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-52484087686183977447367553433130277468362178087399345298871800844428872177236517812643145286097697061549683024272089244918977882986646904 : Int) * 3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504 - (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023 : Int) * 257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955) * (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) = (-310446163958181107324466662132754311724818891108569936778654202875221388866213909679315996727167444441728247890588828031393083539666682633196008607386298024561807 : Int) * 257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 * 3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) = N3.frac (-310446163958181107324466662132754311724818891108569936778654202875221388866213909679315996727167444441728247890588828031393083539666682633196008607386298024561807) (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-310446163958181107324466662132754311724818891108569936778654202875221388866213909679315996727167444441728247890588828031393083539666682633196008607386298024561807 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040) * (145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 : Int) = (70994103754037576626250262176454223404060033530449364030838585896680648738013062876027127535177276981451648448091928169244902750821252550057105863719163421946392383608155704993 : Int) * 1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) + ((q11EdgeS003G000082P07LogK : Rat) * L2.lo)) = N3.frac (70994103754037576626250262176454223404060033530449364030838585896680648738013062876027127535177276981451648448091928169244902750821252550057105863719163421946392383608155704993) (145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-52484087686183977447367553433130277468362178087399345298871800844428872177236517812643145286097697061549683024272089244918977882986646904 : Int) * 3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504 + (987376253234109116038999945925245261162120711714343028519297889215683610289367111433315512130000968723784854447687194338363217554504094205398251023 : Int) * 257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955) * (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) = (-310446163957420827609476398113404281766456452257475103830634158743261529491517833299393184051363791497388147144671513693468364400026142955679040454848141371274097 : Int) * 257286022120994104678511436853694741580480774953566116109314269656447775934843773848125029489265718165184454828356711712708966014058404955 * 3952884350223096215387915869262038779501635413889235018110779192642293674182132237057720091914944907876513063941029755338170576894136469941229553858200159125504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) = N3.frac (-310446163957420827609476398113404281766456452257475103830634158743261529491517833299393184051363791497388147144671513693468364400026142955679040454848141371274097) (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896618237873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-310446163957420827609476398113404281766456452257475103830634158743261529491517833299393184051363791497388147144671513693468364400026142955679040454848141371274097 : Int) * 896618237873 + (1 : Int) * 1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040) * (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) = (-310446163955723493771558801081054062683834621009825307303966942276425187400007200308920854063963726873912283834478740021590658615355650555147037138856103967093617 : Int) * 1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 * 896618237873 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) + ((q11EdgeS003G000082P07LogUp - q11EdgeS003G000082P07LogDown) / q11EdgeS003G000082P07LogDown)) = N3.frac (-310446163955723493771558801081054062683834621009825307303966942276425187400007200308920854063963726873912283834478740021590658615355650555147037138856103967093617) (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-310446163955723493771558801081054062683834621009825307303966942276425187400007200308920854063963726873912283834478740021590658615355650555147037138856103967093617 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040) * (145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 : Int) = (70994103754271952918901412071791913860823169221940540102462902134430087686470719675301803450682098613749468185669113017966872589338282172502609779566411174936691930635305578847 : Int) * 1521860474835892042924347609665884930108129634347355481972649989167283064560120911267222235387253789532457529617296455805195672104242540927373378235407061263319040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) + ((q11EdgeS003G000082P07LogUp - q11EdgeS003G000082P07LogDown) / q11EdgeS003G000082P07LogDown)) + ((q11EdgeS003G000082P07LogK : Rat) * L2.hi)) = N3.frac (70994103754271952918901412071791913860823169221940540102462902134430087686470719675301803450682098613749468185669113017966872589338282172502609779566411174936691930635305578847) (145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537832674359 : Int) * 145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 ≤ (70994103754037576626250262176454223404060033530449364030838585896680648738013062876027127535177276981451648448091928169244902750821252550057105863719163421946392383608155704993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90658363989505303082444586284829531239003946141004237806878797920908148128679105682023008612235501667072720700660226644839555006941608669107288682632933575811899346114280685568 rfl
  have hInt115 : (70994103754037576626250262176454223404060033530449364030838585896680648738013062876027127535177276981451648448091928169244902750821252550057105863719163421946392383608155704993 : Int) * 1099511627776 < ((537832674359 : Int)+1) * 145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54477560810975734336335512598406870329230462652192963156394249446882366298517483908738389263288426930611903934778354421787534694161844101829045759067721528188100653885719314431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) + ((q11EdgeS003G000082P07LogK : Rat) * L2.lo))) = N3.frac (537832674359) 1099511627776 := root129_rdn_cert (537832674359 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537832674362 : Int)-1) * 145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 < (70994103754271952918901412071791913860823169221940540102462902134430087686470719675301803450682098613749468185669113017966872589338282172502609779566411174936691930635305578847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58085973433513196185800455838413000323961483806882946791206540234739111255538938492069682565500759351015138887720434912620477676201419493024118859154249857468918813238883254271 rfl
  have hInt119 : (70994103754271952918901412071791913860823169221940540102462902134430087686470719675301803450682098613749468185669113017966872589338282172502609779566411174936691930635305578847 : Int) * 1099511627776 ≤ (537832674362 : Int) * 145135924800481037418780098883236401568234408793197200963273047367790514427196589590761397875523928597684624635438581066627089701103452770936334441700655104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87049951366967841232979643044823401244272924986314254172066507133051403171657651098691715310023169246669485747718146154006612024902033277912215582546405246531081186761116745728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) + ((q11EdgeS003G000082P07LogUp - q11EdgeS003G000082P07LogDown) / q11EdgeS003G000082P07LogDown)) + ((q11EdgeS003G000082P07LogK : Rat) * L2.hi))) = N3.frac (537832674362) 1099511627776 := root129_rup_cert (537832674362 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082P07LogPositive.lo = N3.frac (537832674359) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G000082P07LogPositive.hi = N3.frac (268916337181) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537832674359 : Int) * 1099511627776 = (537832674359 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) + ((q11EdgeS003G000082P07LogK : Rat) * L2.lo))) = q11EdgeS003G000082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537832674362 : Int) * 549755813888 = (268916337181 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082P07LogY * q11EdgeS003G000082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P07LogY) * q11EdgeS003G000082P07LogP6) / ((1 : Rat) - (q11EdgeS003G000082P07LogY ^ 2))))) + ((q11EdgeS003G000082P07LogUp - q11EdgeS003G000082P07LogDown) / q11EdgeS003G000082P07LogDown)) + ((q11EdgeS003G000082P07LogK : Rat) * L2.hi))) = q11EdgeS003G000082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082P07LogValue : QI := ⟨((537832674359 : Rat) / 1099511627776), ((268916337181 : Rat) / 549755813888)⟩
theorem q11EdgeS003G000082P07LogValue_exact : logI q11EdgeS003G000082P07LogArgument = q11EdgeS003G000082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P07LogArgument q11EdgeS003G000082P07LogK q11EdgeS003G000082P07LogPositive q11EdgeS003G000082P07LogValue q11EdgeS003G000082P07LogK_exact q11EdgeS003G000082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P07LogArgument = N3.frac (648078702884337000727284027458562454644809) (397365366571726091387601004501177500390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397365366571726091387601004501177500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397365366571726091387601004501177500390624 rfl
  have hInt7 : (0 : Int) * 397365366571726091387601004501177500390625 < (648078702884337000727284027458562454644809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648078702884337000727284027458562454644808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P07LogPositive.lo = N3.frac (537832674359) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082P07LogPositive.hi = N3.frac (268916337181) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G000082P07LogValue.lo = N3.frac (537832674359) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082P07LogValue.hi = N3.frac (268916337181) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (537832674359 : Int) * 1099511627776 = (537832674359 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082P07LogPositive.lo = q11EdgeS003G000082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (268916337181 : Int) * 549755813888 = (268916337181 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G000082P07LogPositive.hi = q11EdgeS003G000082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P07AtanMagnitude : Rat := ((794028157458009000803 : Rat) / 132657408568750000000)
def q11EdgeS003G000082P07AtanReduced : Rat := ((132657408568750000000 : Rat) / 794028157458009000803)
def q11EdgeS003G000082P07AtanRatio : Rat := ((-263398523183009000803 : Rat) / 3308770038400786003212)
def q11EdgeS003G000082P07AtanDown : Rat := ((-87527913883 : Rat) / 1099511627776)
def q11EdgeS003G000082P07AtanUp : Rat := ((-43763956941 : Rat) / 549755813888)
def q11EdgeS003G000082P07AtanIndex : Nat := 1
theorem q11EdgeS003G000082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P07AtanArgument = q11EdgeS003G000082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P07AtanArgument = N3.frac (794028157458009000803) (132657408568750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132657408568750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132657408568749999999 rfl
  have hInt5 : (0 : Int) * 132657408568750000000 ≤ (794028157458009000803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794028157458009000803 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P07AtanMagnitude = N3.frac (794028157458009000803) (132657408568750000000) := rfl
  have hInt8 : (132657408568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132657408568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (794028157458009000803 : Int) * 132657408568750000000 = (794028157458009000803 : Int) * 132657408568750000000 := rfl
  have hBridge11 : q11EdgeS003G000082P07AtanArgument = q11EdgeS003G000082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P07AtanMagnitude = q11EdgeS003G000082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P07AtanMagnitude = N3.frac (794028157458009000803) (132657408568750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132657408568750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132657408568749999999 rfl
  have hInt5 : (1 : Int) * 132657408568750000000 < (794028157458009000803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661370748889259000802 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (132657408568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 132657408568750000000 * (794028157458009000803 : Int) = (132657408568750000000 : Int) * 1 * (794028157458009000803 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P07AtanMagnitude) = N3.frac (132657408568750000000) (794028157458009000803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P07AtanReduced = N3.frac (132657408568750000000) (794028157458009000803) := rfl
  have hInt14 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (132657408568750000000 : Int) * 794028157458009000803 = (132657408568750000000 : Int) * 794028157458009000803 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P07AtanMagnitude) = q11EdgeS003G000082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P07AtanIndex_exact : atIdx q11EdgeS003G000082P07AtanReduced = q11EdgeS003G000082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P07AtanReduced = N3.frac (132657408568750000000) (794028157458009000803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (794028157458009000803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794028157458009000802 rfl
  have hInt12 : (1 : Int) * 794028157458009000803 ≤ (132657408568750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267231111091990999197 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G000082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (794028157458009000803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794028157458009000802 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (132657408568750000000 : Int) * 8 < (3 : Int) * 794028157458009000803 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320825203824027002408 rfl
  have hBridge25 : q11EdgeS003G000082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G000082P07AtanIndex]
theorem q11EdgeS003G000082P07AtanRatio_exact : (q11EdgeS003G000082P07AtanReduced - (q11EdgeS003G000082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P07AtanReduced * ((q11EdgeS003G000082P07AtanIndex : Rat) / 4)) = q11EdgeS003G000082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P07AtanReduced = N3.frac (132657408568750000000) (794028157458009000803) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G000082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G000082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G000082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3176112629832036003212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((132657408568750000000 : Int) * 4 - (1 : Int) * 794028157458009000803) * (3176112629832036003212 : Int) = (-263398523183009000803 : Int) * 794028157458009000803 * 4 := rfl
  have hBridge16 : (q11EdgeS003G000082P07AtanReduced - ((q11EdgeS003G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-263398523183009000803) (3176112629832036003212) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132657408568750000000 : Int) * (1 : Int) * (794028157458009000803 : Int) = (33164352142187500000 : Int) * 794028157458009000803 * 4 := rfl
  have hBridge22 : (q11EdgeS003G000082P07AtanReduced * ((q11EdgeS003G000082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (33164352142187500000) (794028157458009000803) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 794028157458009000803 + (33164352142187500000 : Int) * 1) * (794028157458009000803 : Int) = (827192509600196500803 : Int) * 1 * 794028157458009000803 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P07AtanReduced * ((q11EdgeS003G000082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (827192509600196500803) (794028157458009000803) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3176112629832036003212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (794028157458009000803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3308770038400786003212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (827192509600196500803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-263398523183009000803 : Int) * 794028157458009000803 * (3308770038400786003212 : Int) = (-263398523183009000803 : Int) * 3176112629832036003212 * (827192509600196500803 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P07AtanReduced - ((q11EdgeS003G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P07AtanReduced * ((q11EdgeS003G000082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-263398523183009000803) (3308770038400786003212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P07AtanRatio = N3.frac (-263398523183009000803) (3308770038400786003212) := rfl
  have hInt35 : (3308770038400786003212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3308770038400786003212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-263398523183009000803 : Int) * 3308770038400786003212 = (-263398523183009000803 : Int) * 3308770038400786003212 := rfl
  have hBridge38 : ((q11EdgeS003G000082P07AtanReduced - ((q11EdgeS003G000082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P07AtanReduced * ((q11EdgeS003G000082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P07AtanDown_exact : rdn q11EdgeS003G000082P07AtanRatio = q11EdgeS003G000082P07AtanDown := by
  have hBridge1 : q11EdgeS003G000082P07AtanRatio = N3.frac (-263398523183009000803) (3308770038400786003212) := rfl
  have hInt2 : 0 < (3308770038400786003212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-87527913883 : Int) * 3308770038400786003212 ≤ (-263398523183009000803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1049901110085876288068 rfl
  have hInt4 : (-263398523183009000803 : Int) * 1099511627776 < ((-87527913883 : Int)+1) * 3308770038400786003212 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258868928314909715143 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P07AtanRatio) = N3.frac (-87527913883) 1099511627776 := root129_rdn_cert (-87527913883 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87527913883 : Int) * 1099511627776 = (-87527913883 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P07AtanRatio) = q11EdgeS003G000082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P07AtanUp_exact : rup q11EdgeS003G000082P07AtanRatio = q11EdgeS003G000082P07AtanUp := by
  have hBridge1 : q11EdgeS003G000082P07AtanRatio = N3.frac (-263398523183009000803) (3308770038400786003212) := rfl
  have hInt2 : 0 < (3308770038400786003212 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-87527913882 : Int)-1) * 3308770038400786003212 < (-263398523183009000803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049901110085876288067 rfl
  have hInt4 : (-263398523183009000803 : Int) * 1099511627776 ≤ (-87527913882 : Int) * 3308770038400786003212 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2258868928314909715144 rfl
  have hBridge5 : (rup q11EdgeS003G000082P07AtanRatio) = N3.frac (-87527913882) 1099511627776 := root129_rup_cert (-87527913882 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P07AtanUp = N3.frac (-43763956941) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-87527913882 : Int) * 549755813888 = (-43763956941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P07AtanRatio) = q11EdgeS003G000082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P07AtanH0 : Rat := ((8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G000082P07AtanH1 : Rat := ((2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G000082P07AtanH2 : Rat := ((1218909794732113025158852750732199288357312799182880258618501009567164512813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G000082P07AtanH3 : Rat := ((143979205407812281763919301343137171785206922800719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G000082P07AtanH4 : Rat := ((13229233794382532144528735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G000082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P07AtanP1 : Rat := ((7661135708709864137689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082P07AtanP2 : Rat := ((58693000347269392250659560091600947550260721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082P07AtanP3 : Rat := ((449655040811785997346881007045133317729865918847186611699792413769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082P07AtanP4 : Rat := ((3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082P07AtanP5 : Rat := ((26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082P07AtanP6 : Rat := ((202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082P07AtanH6_exact : hsum (-q11EdgeS003G000082P07AtanDown ^ 2) 6 0 = q11EdgeS003G000082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge8 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (-7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P07AtanH5_exact : hsum (-q11EdgeS003G000082P07AtanDown ^ 2) 5 1 = q11EdgeS003G000082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge8 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (-7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7661135708709864137689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH6)) = q11EdgeS003G000082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P07AtanDown ^ 2) 5 0 q11EdgeS003G000082P07AtanH6 q11EdgeS003G000082P07AtanH5 q11EdgeS003G000082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff5d84c41c5d00f4 : q11EdgeS003G000082P07AtanH4 = N3.frac (13229233794382532144528735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanH4_exact : hsum (-q11EdgeS003G000082P07AtanDown ^ 2) 4 2 = q11EdgeS003G000082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge8 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (-7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P07AtanH4 = N3.frac (13229233794382532144528735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff5d84c41c5d00f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7661135708709864137689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7661135708709864137689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH5) = N3.frac (-7661135708709864137689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7661135708709864137689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229233794382532144528735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH5)) = N3.frac (13229233794382532144528735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229233794382532144528735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229233794382532144528735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH5)) = q11EdgeS003G000082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P07AtanDown ^ 2) 4 1 q11EdgeS003G000082P07AtanH5 q11EdgeS003G000082P07AtanH4 q11EdgeS003G000082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c814f621f67abba8 : q11EdgeS003G000082P07AtanH3 = N3.frac (143979205407812281763919301343137171785206922800719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanH3_exact : hsum (-q11EdgeS003G000082P07AtanDown ^ 2) 3 3 = q11EdgeS003G000082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge8 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (-7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P07AtanH3 = N3.frac (143979205407812281763919301343137171785206922800719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c814f621f67abba8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P07AtanH4 = N3.frac (13229233794382532144528735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff5d84c41c5d00f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7661135708709864137689 : Int) * (13229233794382532144528735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-101350955421015305463642442253549594390056993415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH4) = N3.frac (-101350955421015305463642442253549594390056993415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-101350955421015305463642442253549594390056993415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143979205407812281763919301343137171785206922800719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH4)) = N3.frac (143979205407812281763919301343137171785206922800719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143979205407812281763919301343137171785206922800719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143979205407812281763919301343137171785206922800719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH4)) = q11EdgeS003G000082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P07AtanDown ^ 2) 3 2 q11EdgeS003G000082P07AtanH4 q11EdgeS003G000082P07AtanH3 q11EdgeS003G000082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c6c17e087343ca63 : q11EdgeS003G000082P07AtanH2 = N3.frac (1218909794732113025158852750732199288357312799182880258618501009567164512813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanH2_exact : hsum (-q11EdgeS003G000082P07AtanDown ^ 2) 2 4 = q11EdgeS003G000082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge8 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (-7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P07AtanH2 = N3.frac (1218909794732113025158852750732199288357312799182880258618501009567164512813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6c17e087343ca63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P07AtanH3 = N3.frac (143979205407812281763919301343137171785206922800719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c814f621f67abba8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7661135708709864137689 : Int) * (143979205407812281763919301343137171785206922800719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1103044231861463048474483456528648622226708270384735871954417585724198391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH3) = N3.frac (-1103044231861463048474483456528648622226708270384735871954417585724198391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1103044231861463048474483456528648622226708270384735871954417585724198391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218909794732113025158852750732199288357312799182880258618501009567164512813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH3)) = N3.frac (1218909794732113025158852750732199288357312799182880258618501009567164512813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218909794732113025158852750732199288357312799182880258618501009567164512813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218909794732113025158852750732199288357312799182880258618501009567164512813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH3)) = q11EdgeS003G000082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P07AtanDown ^ 2) 2 3 q11EdgeS003G000082P07AtanH3 q11EdgeS003G000082P07AtanH2 q11EdgeS003G000082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d6e4b545d37c194 : q11EdgeS003G000082P07AtanH1 = N3.frac (2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanH1_exact : hsum (-q11EdgeS003G000082P07AtanDown ^ 2) 1 5 = q11EdgeS003G000082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge8 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (-7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P07AtanH1 = N3.frac (2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d6e4b545d37c194
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P07AtanH2 = N3.frac (1218909794732113025158852750732199288357312799182880258618501009567164512813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6c17e087343ca63
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7661135708709864137689 : Int) * (1218909794732113025158852750732199288357312799182880258618501009567164512813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9338233354118401741694576588309749283549436059941660479099670952424617203000269002620802036709157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH2) = N3.frac (-9338233354118401741694576588309749283549436059941660479099670952424617203000269002620802036709157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9338233354118401741694576588309749283549436059941660479099670952424617203000269002620802036709157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH2)) = N3.frac (2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH2)) = q11EdgeS003G000082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P07AtanDown ^ 2) 1 4 q11EdgeS003G000082P07AtanH2 q11EdgeS003G000082P07AtanH1 q11EdgeS003G000082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82928cafc1b9725d : q11EdgeS003G000082P07AtanH0 = N3.frac (8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanH0_exact : hsum (-q11EdgeS003G000082P07AtanDown ^ 2) 0 6 = q11EdgeS003G000082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge8 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (-7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P07AtanH0 = N3.frac (8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82928cafc1b9725d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P07AtanH1 = N3.frac (2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d6e4b545d37c194
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7661135708709864137689 : Int) * (2457726793134532743424555494037522943082574287261992288809733386082239166073639566273900408375036123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18828978497135950159228660670677455681722235069706363698970415194994481534104165058365737541624585777882990055167620739747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH1) = N3.frac (-18828978497135950159228660670677455681722235069706363698970415194994481534104165058365737541624585777882990055167620739747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18828978497135950159228660670677455681722235069706363698970415194994481534104165058365737541624585777882990055167620739747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH1)) = N3.frac (8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P07AtanDown ^ 2)) * q11EdgeS003G000082P07AtanH1)) = q11EdgeS003G000082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P07AtanDown ^ 2) 0 5 q11EdgeS003G000082P07AtanH1 q11EdgeS003G000082P07AtanH0 q11EdgeS003G000082P07AtanH1_exact hBridge33
theorem q11EdgeS003G000082P07AtanP0_exact : (q11EdgeS003G000082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1cfc4148f084f46 : q11EdgeS003G000082P07AtanP1 = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanP1_exact : (q11EdgeS003G000082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P07AtanP1 = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1cfc4148f084f46
  have hBridge2 : q11EdgeS003G000082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge10 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7661135708709864137689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P07AtanP0 * (q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7661135708709864137689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7661135708709864137689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P07AtanP0 * (q11EdgeS003G000082P07AtanDown ^ 2)) = q11EdgeS003G000082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07AtanDown ^ 2) 0 q11EdgeS003G000082P07AtanP0 q11EdgeS003G000082P07AtanP1 q11EdgeS003G000082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0cec1b799c3277b7 : q11EdgeS003G000082P07AtanP2 = N3.frac (58693000347269392250659560091600947550260721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanP2_exact : (q11EdgeS003G000082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P07AtanP2 = N3.frac (58693000347269392250659560091600947550260721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0cec1b799c3277b7
  have hBridge2 : q11EdgeS003G000082P07AtanP1 = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1cfc4148f084f46
  have hBridge3 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge10 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7661135708709864137689 : Int) * (7661135708709864137689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58693000347269392250659560091600947550260721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P07AtanP1 * (q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (58693000347269392250659560091600947550260721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58693000347269392250659560091600947550260721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58693000347269392250659560091600947550260721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P07AtanP1 * (q11EdgeS003G000082P07AtanDown ^ 2)) = q11EdgeS003G000082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07AtanDown ^ 2) 1 q11EdgeS003G000082P07AtanP1 q11EdgeS003G000082P07AtanP2 q11EdgeS003G000082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bcde6384c33422cc : q11EdgeS003G000082P07AtanP3 = N3.frac (449655040811785997346881007045133317729865918847186611699792413769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanP3_exact : (q11EdgeS003G000082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P07AtanP3 = N3.frac (449655040811785997346881007045133317729865918847186611699792413769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcde6384c33422cc
  have hBridge2 : q11EdgeS003G000082P07AtanP2 = N3.frac (58693000347269392250659560091600947550260721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0cec1b799c3277b7
  have hBridge3 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge10 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58693000347269392250659560091600947550260721 : Int) * (7661135708709864137689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (449655040811785997346881007045133317729865918847186611699792413769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P07AtanP2 * (q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (449655040811785997346881007045133317729865918847186611699792413769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (449655040811785997346881007045133317729865918847186611699792413769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (449655040811785997346881007045133317729865918847186611699792413769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P07AtanP2 * (q11EdgeS003G000082P07AtanDown ^ 2)) = q11EdgeS003G000082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07AtanDown ^ 2) 2 q11EdgeS003G000082P07AtanP2 q11EdgeS003G000082P07AtanP3 q11EdgeS003G000082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7ee3fff7450a5441 : q11EdgeS003G000082P07AtanP4 = N3.frac (3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanP4_exact : (q11EdgeS003G000082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P07AtanP4 = N3.frac (3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ee3fff7450a5441
  have hBridge2 : q11EdgeS003G000082P07AtanP3 = N3.frac (449655040811785997346881007045133317729865918847186611699792413769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcde6384c33422cc
  have hBridge3 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge10 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (449655040811785997346881007045133317729865918847186611699792413769 : Int) * (7661135708709864137689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P07AtanP3 * (q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P07AtanP3 * (q11EdgeS003G000082P07AtanDown ^ 2)) = q11EdgeS003G000082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07AtanDown ^ 2) 3 q11EdgeS003G000082P07AtanP3 q11EdgeS003G000082P07AtanP4 q11EdgeS003G000082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c0b6f2509beb7ded : q11EdgeS003G000082P07AtanP5 = N3.frac (26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanP5_exact : (q11EdgeS003G000082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P07AtanP5 = N3.frac (26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0b6f2509beb7ded
  have hBridge2 : q11EdgeS003G000082P07AtanP4 = N3.frac (3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ee3fff7450a5441
  have hBridge3 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge10 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3444868289764564999331953915055118955960570785426766471756858014391135583792435075439841 : Int) * (7661135708709864137689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P07AtanP4 * (q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P07AtanP4 * (q11EdgeS003G000082P07AtanDown ^ 2)) = q11EdgeS003G000082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07AtanDown ^ 2) 4 q11EdgeS003G000082P07AtanP4 q11EdgeS003G000082P07AtanP5 q11EdgeS003G000082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a41c5635515bd40d : q11EdgeS003G000082P07AtanP6 = N3.frac (202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanP6_exact : (q11EdgeS003G000082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P07AtanP6 = N3.frac (202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a41c5635515bd40d
  have hBridge2 : q11EdgeS003G000082P07AtanP5 = N3.frac (26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0b6f2509beb7ded
  have hBridge3 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-87527913883 : Int) * (-87527913883 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7661135708709864137689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P07AtanDown ^ 2) = (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanDown) := pow_two q11EdgeS003G000082P07AtanDown
  have hBridge10 : (q11EdgeS003G000082P07AtanDown ^ 2) = N3.frac (7661135708709864137689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26391603466517588287434931402118138948671297856872875183034855457271165686919422630278140220131048393860267449 : Int) * (7661135708709864137689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P07AtanP5 * (q11EdgeS003G000082P07AtanDown ^ 2)) = N3.frac (202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P07AtanP5 * (q11EdgeS003G000082P07AtanDown ^ 2)) = q11EdgeS003G000082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P07AtanDown ^ 2) 5 q11EdgeS003G000082P07AtanP5 q11EdgeS003G000082P07AtanP6 q11EdgeS003G000082P07AtanP5_exact hBridge19
def q11EdgeS003G000082P07AtanSeries : QI := ⟨((-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067 : Rat) / (45045 * 2 ^ 520)), ((-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G000082P07AtanShifted : QI := ⟨((2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G000082P07AtanPositive : QI := ⟨((20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G000082P07AtanValue : QI := ⟨((772547829471 : Rat) / 549755813888), ((24142119671 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_7abb815ceb33d332 : q11EdgeS003G000082P07AtanSeries.lo = N3.frac (-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ae9df0bce53379f : q11EdgeS003G000082P07AtanSeries.hi = N3.frac (-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanSeries_exact : atser q11EdgeS003G000082P07AtanRatio = q11EdgeS003G000082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P07AtanRatio q11EdgeS003G000082P07AtanDown q11EdgeS003G000082P07AtanUp q11EdgeS003G000082P07AtanH0 q11EdgeS003G000082P07AtanP6 q11EdgeS003G000082P07AtanSeries
    q11EdgeS003G000082P07AtanDown_exact q11EdgeS003G000082P07AtanUp_exact q11EdgeS003G000082P07AtanH0_exact q11EdgeS003G000082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P07AtanDown = N3.frac (-87527913883) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082P07AtanUp = N3.frac (-43763956941) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082P07AtanH0 = N3.frac (8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82928cafc1b9725d
  have hBridge7 : q11EdgeS003G000082P07AtanP6 = N3.frac (202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a41c5635515bd40d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-87527913883 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87527913882 rfl
  have hBridge11 : q11EdgeS003G000082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-87527913883 : Int) * (8928666849074002312998531270319758688870708337083553108259264255218349528754250574333355411574053000147521500830402443808093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-781507583055746232746278256534030432392816349849459371835373857767691830914195676540453222598685732474190048220574378089867510682455119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanH0) = N3.frac (-781507583055746232746278256534030432392816349849459371835373857767691830914195676540453222598685732474190048220574378089867510682455119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G000082P07AtanDown) = N3.frac (87527913883) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-87527913883) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (87527913883 : Int) * (202189655727448930875899851684709704987632719578896693166848904236217961394049289046956043304545099559268898222647116086643300785361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17697238774545567740986181978391743526011852259334757783661425440460599614516164800359343701646642216713349378072148537130018797679943875066763 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G000082P07AtanDown) * q11EdgeS003G000082P07AtanP6) = N3.frac (17697238774545567740986181978391743526011852259334757783661425440460599614516164800359343701646642216713349378072148537130018797679943875066763) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17697238774545567740986181978391743526011852259334757783661425440460599614516164800359343701646642216713349378072148537130018797679943875066763 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17697238774545567740986181978391743526011852259334757783661425440460599614516164800359343701646642216713349378072148537130018797679943875066763 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G000082P07AtanDown) * q11EdgeS003G000082P07AtanP6) / (13 : Rat)) = N3.frac (17697238774545567740986181978391743526011852259334757783661425440460599614516164800359343701646642216713349378072148537130018797679943875066763) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-781507583055746232746278256534030432392816349849459371835373857767691830914195676540453222598685732474190048220574378089867510682455119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17697238774545567740986181978391743526011852259334757783661425440460599614516164800359343701646642216713349378072148537130018797679943875066763 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanH0) - (((-q11EdgeS003G000082P07AtanDown) * q11EdgeS003G000082P07AtanP6) / (13 : Rat))) = N3.frac (-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-781507583055746232746278256534030432392816349849459371835373857767691830914195676540453222598685732474190048220574378089867510682455119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17697238774545567740986181978391743526011852259334757783661425440460599614516164800359343701646642216713349378072148537130018797679943875066763 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12282201039949245351496344811337218731513361414869464346847155086790577026819214137821245084529146544074042821726511652262449154338903664634883020982029611160477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanH0) + (((-q11EdgeS003G000082P07AtanDown) * q11EdgeS003G000082P07AtanP6) / (13 : Rat))) = N3.frac (-12282201039949245351496344811337218731513361414869464346847155086790577026819214137821245084529146544074042821726511652262449154338903664634883020982029611160477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-43763956941 : Int) * 1099511627776 - (-87527913883 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G000082P07AtanUp - q11EdgeS003G000082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-12282201039949245351496344811337218731513361414869464346847155086790577026819214137821245084529146544074042821726511652262449154338903664634883020982029611160477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanH0) + (((-q11EdgeS003G000082P07AtanDown) * q11EdgeS003G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P07AtanUp - q11EdgeS003G000082P07AtanDown)) = N3.frac (-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G000082P07AtanSeries.lo = N3.frac (-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7abb815ceb33d332
  have hBridge53 : q11EdgeS003G000082P07AtanSeries.hi = N3.frac (-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae9df0bce53379f
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanH0) - (((-q11EdgeS003G000082P07AtanDown) * q11EdgeS003G000082P07AtanP6) / (13 : Rat))) = q11EdgeS003G000082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G000082P07AtanDown * q11EdgeS003G000082P07AtanH0) + (((-q11EdgeS003G000082P07AtanDown) * q11EdgeS003G000082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P07AtanUp - q11EdgeS003G000082P07AtanDown)) = q11EdgeS003G000082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1bec90b00fb94323 : q11EdgeS003G000082P07AtanShifted.lo = N3.frac (2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25817b4115f6596b : q11EdgeS003G000082P07AtanShifted.hi = N3.frac (2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanShifted_exact : atanS q11EdgeS003G000082P07AtanReduced = q11EdgeS003G000082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P07AtanReduced q11EdgeS003G000082P07AtanRatio q11EdgeS003G000082P07AtanIndex q11EdgeS003G000082P07AtanSeries q11EdgeS003G000082P07AtanShifted
    q11EdgeS003G000082P07AtanIndex_exact q11EdgeS003G000082P07AtanRatio_exact q11EdgeS003G000082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G000082P07AtanSeries.lo = N3.frac (-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7abb815ceb33d332
  have hBridge9 : q11EdgeS003G000082P07AtanSeries.hi = N3.frac (-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae9df0bce53379f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12282201039949367993361052412121663765754471669652099608983312276662017800497516529776573681551213034325895232957073475773639194328265975665150942993083823828067 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G000082P07AtanSeries.lo) = N3.frac (2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12282201039808626188047360941274634684297328238627018743510811461300126301572889267846108742170827355661547825885617248150085393010578210570409480170407770182557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G000082P07AtanSeries.hi) = N3.frac (2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G000082P07AtanShifted.lo = N3.frac (2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bec90b00fb94323
  have hBridge21 : q11EdgeS003G000082P07AtanShifted.hi = N3.frac (2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25817b4115f6596b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G000082P07AtanSeries.lo) = q11EdgeS003G000082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G000082P07AtanSeries.hi) = q11EdgeS003G000082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G000082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eff0e956b6546aa3 : q11EdgeS003G000082P07AtanPositive.lo = N3.frac (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d911e109b8660638 : q11EdgeS003G000082P07AtanPositive.hi = N3.frac (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P07AtanPositive_exact : atanP q11EdgeS003G000082P07AtanMagnitude = q11EdgeS003G000082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P07AtanMagnitude q11EdgeS003G000082P07AtanReduced q11EdgeS003G000082P07AtanShifted q11EdgeS003G000082P07AtanPositive
    q11EdgeS003G000082P07AtanReduced_exact q11EdgeS003G000082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P07AtanMagnitude = N3.frac (794028157458009000803) (132657408568750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132657408568750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132657408568749999999 rfl
  have hInt7 : (1 : Int) * 132657408568750000000 < (794028157458009000803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661370748889259000802 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P07AtanShifted.lo = N3.frac (2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bec90b00fb94323
  have hBridge24 : q11EdgeS003G000082P07AtanShifted.hi = N3.frac (2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25817b4115f6596b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2440885478352137522886414454481264070300303977500256697550238191075650733782302441329111636143228965652851204118371657296956095620974063589096448218778367376104368096209879283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P07AtanShifted.hi) = N3.frac (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2440885478338715338359692854764351572201119640597666687580107029533059000699454763292471685192937036833937924958344015232622550540377423923013720522157112467919611139692347149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P07AtanShifted.lo) = N3.frac (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P07AtanPositive.lo = N3.frac (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eff0e956b6546aa3
  have hBridge46 : q11EdgeS003G000082P07AtanPositive.hi = N3.frac (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d911e109b8660638
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P07AtanShifted.hi) = q11EdgeS003G000082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P07AtanShifted.lo) = q11EdgeS003G000082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P07AtanValue_exact : atanI q11EdgeS003G000082P07AtanArgument = q11EdgeS003G000082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P07AtanArgument q11EdgeS003G000082P07AtanMagnitude q11EdgeS003G000082P07AtanPositive q11EdgeS003G000082P07AtanValue
    q11EdgeS003G000082P07AtanMagnitude_exact q11EdgeS003G000082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P07AtanArgument = N3.frac (794028157458009000803) (132657408568750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132657408568750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132657408568749999999 rfl
  have hInt7 : (0 : Int) * 132657408568750000000 ≤ (794028157458009000803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794028157458009000803 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P07AtanPositive.lo = N3.frac (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eff0e956b6546aa3
  have hBridge10 : q11EdgeS003G000082P07AtanPositive.hi = N3.frac (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d911e109b8660638
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1545095658942 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5840214087360952568685517842472758289958318440319606296425411312395590172376047454177431993881108440245427789809853860555808000883881168286925260711609564872957197164899991552 rfl
  have hInt13 : (20720487500108359407086554173384134386629128836431669860337544135596966420402399211279494311556658385833825621879481437113273119838758031818007323759836576767380551635936132877 : Int) * 1099511627776 < ((1545095658942 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8904773905907218484788895146887162091201545656081379047802074655193444513528809078294258137000926835640741278842740479305211131227059584721793091814734627127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P07AtanPositive.lo) = N3.frac (1545095658942) 1099511627776 := root129_rdn_cert (1545095658942 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1545095658944 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5853074132439716538811578860585796905934403289647806197678506835738730537319236689232887028485612951203054904594999552657056749633255980256298279439872346013317128443444330495 rfl
  have hInt17 : (20720487500121781591687000713067387739995685238281059472213474617621563080206384319154079435936474597315097351693919255557037510262617643183395147117012535440608900355085385971 : Int) * 1099511627776 ≤ (1545095658944 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8891913860828454514662834128774123475225460806753179146548979131850304148585619843238803102396422324683114164057594787203962382477684772752420073086471845986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G000082P07AtanPositive.hi) = N3.frac (1545095658944) 1099511627776 := root129_rup_cert (1545095658944 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P07AtanValue.lo = N3.frac (772547829471) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G000082P07AtanValue.hi = N3.frac (24142119671) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1545095658942 : Int) * 549755813888 = (772547829471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P07AtanPositive.lo) = q11EdgeS003G000082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1545095658944 : Int) * 17179869184 = (24142119671 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P07AtanPositive.hi) = q11EdgeS003G000082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P07 : EV := ⟨⟨((-721081614069 : Rat) / 1099511627776), ((-721081614065 : Rat) / 1099511627776)⟩, ⟨((537832674359 : Rat) / 2199023255552), ((268916337181 : Rat) / 1099511627776)⟩, ⟨((772547829471 : Rat) / 549755813888), ((24142119671 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS003G000082P07AtU_exact : edge q11EdgeS003G000082P07U q11EdgeS003G000082Y = q11EdgeS003G000082P07 := by
  refine q11Edge082_exact q11EdgeS003G000082P07U q11EdgeS003G000082Y q11EdgeS003G000082P07LogArgument q11EdgeS003G000082P07AtanArgument q11EdgeS003G000082P07LogValue q11EdgeS003G000082P07AtanValue q11EdgeS003G000082P07
    q11EdgeS003G000082P07LogArgument_exact q11EdgeS003G000082P07AtanArgument_exact q11EdgeS003G000082P07LogValue_exact q11EdgeS003G000082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P07U = N3.frac (794028157458009000803) (630369230349742000625) := rfl
  have hBridge5 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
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
  have hInt17 : 0 < (630369230349742000625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630369230349742000624 rfl
  have hInt18 : (0 : Int) * 630369230349742000625 ≤ (794028157458009000803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794028157458009000803 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P07LogValue.lo = N3.frac (537832674359) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082P07LogValue.hi = N3.frac (268916337181) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (537832674359 : Int) * (2199023255552 : Int) = (537832674359 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.lo) = N3.frac (537832674359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (268916337181 : Int) * (1099511627776 : Int) = (268916337181 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.hi) = N3.frac (268916337181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P07AtanValue.lo = N3.frac (772547829471) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G000082P07AtanValue.hi = N3.frac (24142119671) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((537832674359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661190581193 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1661190581193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630369230349742000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386196597123498257777657118720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (794028157458009000803 : Int) * (-1661190581193 : Int) * (1386196597123498257777657118720000 : Int) = (-1319032096371276889536560773697979 : Int) * 630369230349742000625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1319032096371276889536560773697979) (1386196597123498257777657118720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (772547829471 : Int) * (4331864366010932055555178496 : Int) = (1281052413162943114745390625 : Int) * 1008590768559587201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P07AtanValue.lo) = N3.frac (1281052413162943114745390625) (4331864366010932055555178496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386196597123498257777657118720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386196597123498257777657118720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1319032096371276889536560773697979 : Int) * 4331864366010932055555178496 + (1281052413162943114745390625 : Int) * 1386196597123498257777657118720000) * (1386196597123498257777657118720000 : Int) = (-909095324159135092818035773697979 : Int) * 1386196597123498257777657118720000 * 4331864366010932055555178496 := rfl
  have hBridge57 : ((q11EdgeS003G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P07AtanValue.lo)) = N3.frac (-909095324159135092818035773697979) (1386196597123498257777657118720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((268916337181 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830595290595 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.hi) - (1 : Rat)) = N3.frac (-830595290595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630369230349742000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138619659712349825777765711872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (794028157458009000803 : Int) * (-830595290595 : Int) * (138619659712349825777765711872000 : Int) = (-131903209636889480506418674669557 : Int) * 630369230349742000625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.hi) - (1 : Rat))) = N3.frac (-131903209636889480506418674669557) (138619659712349825777765711872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135370761437841626736099328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (24142119671 : Int) * (135370761437841626736099328 : Int) = (40032887911393791636015625 : Int) * 1008590768559587201 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P07AtanValue.hi) = N3.frac (40032887911393791636015625) (135370761437841626736099328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138619659712349825777765711872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135370761437841626736099328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138619659712349825777765711872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-131903209636889480506418674669557 : Int) * 135370761437841626736099328 + (40032887911393791636015625 : Int) * 138619659712349825777765711872000) * (138619659712349825777765711872000 : Int) = (-90909532415622237871138674669557 : Int) * 138619659712349825777765711872000 * 135370761437841626736099328 := rfl
  have hBridge77 : ((q11EdgeS003G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P07AtanValue.hi)) = N3.frac (-90909532415622237871138674669557) (138619659712349825777765711872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386196597123498257777657118720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-721081614069 : Int) * 1386196597123498257777657118720000 ≤ (-909095324159135092818035773697979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006441881379067582201097980215296 rfl
  have hInt80 : (-909095324159135092818035773697979 : Int) * 1099511627776 < ((-721081614069 : Int)+1) * 1386196597123498257777657118720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379754715744430675576559138504703 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P07AtanValue.lo))) = N3.frac (-721081614069) 1099511627776 := root129_rdn_cert (-721081614069 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138619659712349825777765711872000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-721081614065 : Int)-1) * 138619659712349825777765711872000 < (-90909532415622237871138674669557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5041511865636215301342408736767 rfl
  have hInt84 : (-90909532415622237871138674669557 : Int) * 1099511627776 ≤ (-721081614065 : Int) * 138619659712349825777765711872000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133578147846713610476423303135232 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P07AtanValue.hi))) = N3.frac (-721081614065) 1099511627776 := root129_rup_cert (-721081614065 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P07.g.lo = N3.frac (-721081614069) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-721081614069 : Int) * 1099511627776 = (-721081614069 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P07AtanValue.lo))) = q11EdgeS003G000082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P07.g.hi = N3.frac (-721081614065) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-721081614065 : Int) * 1099511627776 = (-721081614065 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P07AtanValue.hi))) = q11EdgeS003G000082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P07.l.lo = N3.frac (537832674359) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (537832674359 : Int) * 2199023255552 = (537832674359 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.lo) = q11EdgeS003G000082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P07.l.hi = N3.frac (268916337181) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (268916337181 : Int) * 1099511627776 = (268916337181 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P07LogValue.hi) = q11EdgeS003G000082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P07.a.lo = N3.frac (772547829471) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (772547829471 : Int) * 549755813888 = (772547829471 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G000082P07AtanValue.lo = q11EdgeS003G000082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P07.a.hi = N3.frac (24142119671) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (24142119671 : Int) * 17179869184 = (24142119671 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS003G000082P07AtanValue.hi = q11EdgeS003G000082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P07_exact : edge (q11EdgeS003G000082X - pinnedEdge 7) q11EdgeS003G000082Y = q11EdgeS003G000082P07 := by
  rw [q11EdgeS003G000082P07U_exact]
  exact q11EdgeS003G000082P07AtU_exact

end Li2Lean.P0.Q11Data
end
