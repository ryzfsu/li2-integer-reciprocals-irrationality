/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082P01U : Rat := ((317310578631853466743 : Rat) / 156432161782457222500)
def q11EdgeS001G004082P01LogArgument : Rat := ((100835264968460399466328080843147407028049 : Rat) / 24471021239932870023704950042414506250000)
def q11EdgeS001G004082P01AtanArgument : Rat := ((317310578631853466743 : Rat) / 12217268793750000000)
theorem q11EdgeS001G004082P01U_exact : q11EdgeS001G004082X - pinnedEdge 1 = q11EdgeS001G004082P01U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (12 : Int) * 312864323564914445000) * (156432161782457222500 : Int) = (317310578631853466743 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 1) = N3.frac (317310578631853466743) (156432161782457222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P01U = N3.frac (317310578631853466743) (156432161782457222500) := rfl
  have hInt9 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317310578631853466743 : Int) * 156432161782457222500 = (317310578631853466743 : Int) * 156432161782457222500 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 1) = q11EdgeS001G004082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P01LogArgument_exact : q11EdgeS001G004082P01U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P01LogArgument := by
  have hBridge1 : q11EdgeS001G004082P01U = N3.frac (317310578631853466743) (156432161782457222500) := rfl
  have hInt2 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317310578631853466743 : Int) * (317310578631853466743 : Int) * (24471021239932870023704950042414506250000 : Int) = (100686003311681661886289018343147407028049 : Int) * 156432161782457222500 * 156432161782457222500 := rfl
  have hBridge6 : (q11EdgeS001G004082P01U * q11EdgeS001G004082P01U) = N3.frac (100686003311681661886289018343147407028049) (24471021239932870023704950042414506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01U ^ 2) = (q11EdgeS001G004082P01U * q11EdgeS001G004082P01U) := pow_two q11EdgeS001G004082P01U
  have hBridge8 : (q11EdgeS001G004082P01U ^ 2) = N3.frac (100686003311681661886289018343147407028049) (24471021239932870023704950042414506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100686003311681661886289018343147407028049 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 24471021239932870023704950042414506250000) * (24471021239932870023704950042414506250000 : Int) = (100835264968460399466328080843147407028049 : Int) * 24471021239932870023704950042414506250000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P01U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (100835264968460399466328080843147407028049) (24471021239932870023704950042414506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P01LogArgument = N3.frac (100835264968460399466328080843147407028049) (24471021239932870023704950042414506250000) := rfl
  have hInt23 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100835264968460399466328080843147407028049 : Int) * 24471021239932870023704950042414506250000 = (100835264968460399466328080843147407028049 : Int) * 24471021239932870023704950042414506250000 := rfl
  have hBridge26 : ((q11EdgeS001G004082P01U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P01AtanArgument_exact : q11EdgeS001G004082P01U / q11EdgeS001G004082Y = q11EdgeS001G004082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P01U = N3.frac (317310578631853466743) (156432161782457222500) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317310578631853466743 : Int) * 62572864712982889 * (12217268793750000000 : Int) = (317310578631853466743 : Int) * 156432161782457222500 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P01U / q11EdgeS001G004082Y) = N3.frac (317310578631853466743) (12217268793750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P01AtanArgument = N3.frac (317310578631853466743) (12217268793750000000) := rfl
  have hInt10 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317310578631853466743 : Int) * 12217268793750000000 = (317310578631853466743 : Int) * 12217268793750000000 := rfl
  have hBridge13 : (q11EdgeS001G004082P01U / q11EdgeS001G004082Y) = q11EdgeS001G004082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P01LogK : Int := 2
def q11EdgeS001G004082P01LogDown : Rat := ((1132661620817 : Rat) / 1099511627776)
def q11EdgeS001G004082P01LogUp : Rat := ((566330810409 : Rat) / 549755813888)
def q11EdgeS001G004082P01LogY : Rat := ((33149993041 : Rat) / 2232173248593)
theorem q11EdgeS001G004082P01LogK_exact : logRed q11EdgeS001G004082P01LogArgument = q11EdgeS001G004082P01LogK := by
  have hBridge1 : q11EdgeS001G004082P01LogArgument = N3.frac (100835264968460399466328080843147407028049) (24471021239932870023704950042414506250000) := rfl
  have hInt2 : (24471021239932870023704950042414506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6746829596624168074581837357549696044449 : Int) * 100835264968460399466328080843147407028049 + (-27800979101046910861442686651081117494495 : Int) * 24471021239932870023704950042414506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P01LogArgument.num = (100835264968460399466328080843147407028049 : Int) ∧ q11EdgeS001G004082P01LogArgument.den = (24471021239932870023704950042414506250000 : Nat) := N3.canonical hInt2 (6746829596624168074581837357549696044449) (-27800979101046910861442686651081117494495) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100835264968460399466328080843147407028049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100835264968460399466328080843147407028049 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100835264968460399466328080843147407028049 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24471021239932870023704950042414506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24471021239932870023704950042414506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24471021239932870023704950042414506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100835264968460399466328080843147407028049 : Int) * 1 * (97884084959731480094819800169658025000000 : Int) = (100835264968460399466328080843147407028049 : Int) * 24471021239932870023704950042414506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P01LogArgument / pow2z (2 : Int)) = N3.frac (100835264968460399466328080843147407028049) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100835264968460399466328080843147407028049 : Int) * 3 ≤ (4 : Int) * 97884084959731480094819800169658025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89030544933544721980294958149189878915853 rfl
  have hBridge42 : (q11EdgeS001G004082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt45 : (2 : Int) * 97884084959731480094819800169658025000000 ≤ (100835264968460399466328080843147407028049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106737624985918238209344642190126171084147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G004082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100835264968460399466328080843147407028049 : Int) - (Nat.log2 24471021239932870023704950042414506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G004082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G004082P01LogDown_exact : rdn (q11EdgeS001G004082P01LogArgument / pow2z q11EdgeS001G004082P01LogK) = q11EdgeS001G004082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogArgument = N3.frac (100835264968460399466328080843147407028049) (24471021239932870023704950042414506250000) := rfl
  have hInt10 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100835264968460399466328080843147407028049 : Int) * 1 * (97884084959731480094819800169658025000000 : Int) = (100835264968460399466328080843147407028049 : Int) * 24471021239932870023704950042414506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P01LogArgument / pow2z q11EdgeS001G004082P01LogK) = N3.frac (100835264968460399466328080843147407028049) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97884084959731480094819800169658025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132661620817 : Int) * 97884084959731480094819800169658025000000 ≤ (100835264968460399466328080843147407028049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17772696520622163798217855412672054489024 rfl
  have hInt18 : (100835264968460399466328080843147407028049 : Int) * 1099511627776 < ((1132661620817 : Int)+1) * 97884084959731480094819800169658025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80111388439109316296601944756985970510975 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P01LogArgument / pow2z q11EdgeS001G004082P01LogK)) = N3.frac (1132661620817) 1099511627776 := root129_rdn_cert (1132661620817 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P01LogDown = N3.frac (1132661620817) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132661620817 : Int) * 1099511627776 = (1132661620817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P01LogArgument / pow2z q11EdgeS001G004082P01LogK)) = q11EdgeS001G004082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P01LogUp_exact : rup (q11EdgeS001G004082P01LogArgument / pow2z q11EdgeS001G004082P01LogK) = q11EdgeS001G004082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogArgument = N3.frac (100835264968460399466328080843147407028049) (24471021239932870023704950042414506250000) := rfl
  have hInt10 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100835264968460399466328080843147407028049 : Int) * 1 * (97884084959731480094819800169658025000000 : Int) = (100835264968460399466328080843147407028049 : Int) * 24471021239932870023704950042414506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P01LogArgument / pow2z q11EdgeS001G004082P01LogK) = N3.frac (100835264968460399466328080843147407028049) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97884084959731480094819800169658025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132661620818 : Int)-1) * 97884084959731480094819800169658025000000 < (100835264968460399466328080843147407028049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17772696520622163798217855412672054489023 rfl
  have hInt18 : (100835264968460399466328080843147407028049 : Int) * 1099511627776 ≤ (1132661620818 : Int) * 97884084959731480094819800169658025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80111388439109316296601944756985970510976 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P01LogArgument / pow2z q11EdgeS001G004082P01LogK)) = N3.frac (1132661620818) 1099511627776 := root129_rup_cert (1132661620818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P01LogUp = N3.frac (566330810409) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132661620818 : Int) * 549755813888 = (566330810409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P01LogArgument / pow2z q11EdgeS001G004082P01LogK)) = q11EdgeS001G004082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P01LogY_exact : logCoordinate q11EdgeS001G004082P01LogDown = q11EdgeS001G004082P01LogY := by
  have hBridge1 : q11EdgeS001G004082P01LogDown = N3.frac (1132661620817) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1132661620817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (33149993041 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P01LogDown - (1 : Rat)) = N3.frac (33149993041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1132661620817 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2232173248593 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P01LogDown + (1 : Rat)) = N3.frac (2232173248593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33149993041 : Int) * 1099511627776 * (2232173248593 : Int) = (33149993041 : Int) * 1099511627776 * (2232173248593 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P01LogDown - (1 : Rat)) / (q11EdgeS001G004082P01LogDown + (1 : Rat))) = N3.frac (33149993041) (2232173248593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P01LogDown = ((q11EdgeS001G004082P01LogDown - (1 : Rat)) / (q11EdgeS001G004082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P01LogDown = N3.frac (33149993041) (2232173248593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt23 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33149993041 : Int) * 2232173248593 = (33149993041 : Int) * 2232173248593 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P01LogDown = q11EdgeS001G004082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P01LogH0 : Rat := ((11943633178522591908438815331365743236040173318625216266308038550359253870191295855674184879445321990604271269145959258225412 : Rat) / 11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635)
def q11EdgeS001G004082P01LogH1 : Rat := ((799070225430569635391205581598263427970348228386297225715208409057795741865841004917564489295676217 : Rat) / 2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115)
def q11EdgeS001G004082P01LogH2 : Rat := ((96225759738303620897964757888974989095039241336342828665998496046084613152 : Rat) / 481053001958927314786405325593615045624203239448583689555322838820477430635)
def q11EdgeS001G004082P01LogH3 : Rat := ((2758948494147495359747792831316121886495684327005 : Rat) / 19309326530216036055565291421463941702330042015823)
def q11EdgeS001G004082P01LogH4 : Rat := ((61524648515627454407548 : Rat) / 553621934637136330719961)
def q11EdgeS001G004082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P01LogP1 : Rat := ((1098922038618348427681 : Rat) / 4982597411734226976479649)
def q11EdgeS001G004082P01LogP2 : Rat := ((1207629646961106873064955045771564887037761 : Rat) / 24826276967420617785726803256167925045852911163201)
def q11EdgeS001G004082P01LogP3 : Rat := ((1327090833534455965103709259996788770048570636475585892024662241 : Rat) / 123699343360867023802218512295501011731937975858207234457083015696694196449)
def q11EdgeS001G004082P01LogP4 : Rat := ((1458369364219407622698923615314753013657262969891319504773933739818082892397439893121 : Rat) / 616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401)
def q11EdgeS001G004082P01LogP5 : Rat := ((1602634234786536107232246523149121896415878874292726345553563853865218902736117052816713167059075037882401 : Rat) / 3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249)
def q11EdgeS001G004082P01LogP6 : Rat := ((1761170080451177113148244085112841262610401001443476295432666215160551828514490490887654122466379426154004243770016170131142081 : Rat) / 15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601)
theorem q11EdgeS001G004082P01LogH6_exact : hsum (q11EdgeS001G004082P01LogY ^ 2) 6 0 = q11EdgeS001G004082P01LogH6 := by
  have hBridge1 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt2 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge6 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge8 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P01LogH5_exact : hsum (q11EdgeS001G004082P01LogY ^ 2) 5 1 = q11EdgeS001G004082P01LogH5 := by
  have hBridge1 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt2 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge6 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge8 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1098922038618348427681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4982597411734226976479649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH6)) = q11EdgeS001G004082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 5 0 q11EdgeS001G004082P01LogH6 q11EdgeS001G004082P01LogH5 q11EdgeS001G004082P01LogH6_exact hBridge32
theorem q11EdgeS001G004082P01LogH4_exact : hsum (q11EdgeS001G004082P01LogY ^ 2) 4 2 = q11EdgeS001G004082P01LogH4 := by
  have hBridge1 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt2 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge6 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge8 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogH4 = N3.frac (61524648515627454407548) (553621934637136330719961) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1098922038618348427681 : Int) * (1 : Int) * (4982597411734226976479649 : Int) = (99902003510758947971 : Int) * 4982597411734226976479649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH5) = N3.frac (99902003510758947971) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (553621934637136330719961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4982597411734226976479649 + (99902003510758947971 : Int) * 9) * (553621934637136330719961 : Int) = (61524648515627454407548 : Int) * 9 * 4982597411734226976479649 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH5)) = N3.frac (61524648515627454407548) (553621934637136330719961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (553621934637136330719961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (553621934637136330719961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61524648515627454407548 : Int) * 553621934637136330719961 = (61524648515627454407548 : Int) * 553621934637136330719961 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH5)) = q11EdgeS001G004082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 4 1 q11EdgeS001G004082P01LogH5 q11EdgeS001G004082P01LogH4 q11EdgeS001G004082P01LogH5_exact hBridge32
theorem q11EdgeS001G004082P01LogH3_exact : hsum (q11EdgeS001G004082P01LogY ^ 2) 3 3 = q11EdgeS001G004082P01LogH3 := by
  have hBridge1 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt2 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge6 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge8 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogH3 = N3.frac (2758948494147495359747792831316121886495684327005) (19309326530216036055565291421463941702330042015823) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P01LogH4 = N3.frac (61524648515627454407548) (553621934637136330719961) := rfl
  have hInt19 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553621934637136330719961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2758475218602290865080755917351991671761434573689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1098922038618348427681 : Int) * (61524648515627454407548 : Int) * (2758475218602290865080755917351991671761434573689 : Int) = (67610792172070666719559137732887819178536188 : Int) * 4982597411734226976479649 * 553621934637136330719961 := rfl
  have hBridge23 : ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH4) = N3.frac (67610792172070666719559137732887819178536188) (2758475218602290865080755917351991671761434573689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2758475218602290865080755917351991671761434573689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19309326530216036055565291421463941702330042015823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2758475218602290865080755917351991671761434573689 + (67610792172070666719559137732887819178536188 : Int) * 7) * (19309326530216036055565291421463941702330042015823 : Int) = (2758948494147495359747792831316121886495684327005 : Int) * 7 * 2758475218602290865080755917351991671761434573689 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH4)) = N3.frac (2758948494147495359747792831316121886495684327005) (19309326530216036055565291421463941702330042015823) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19309326530216036055565291421463941702330042015823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19309326530216036055565291421463941702330042015823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2758948494147495359747792831316121886495684327005 : Int) * 19309326530216036055565291421463941702330042015823 = (2758948494147495359747792831316121886495684327005 : Int) * 19309326530216036055565291421463941702330042015823 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH4)) = q11EdgeS001G004082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 3 2 q11EdgeS001G004082P01LogH4 q11EdgeS001G004082P01LogH3 q11EdgeS001G004082P01LogH4_exact hBridge32
theorem q11EdgeS001G004082P01LogH2_exact : hsum (q11EdgeS001G004082P01LogY ^ 2) 2 4 = q11EdgeS001G004082P01LogH2 := by
  have hBridge1 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt2 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge6 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge8 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogH2 = N3.frac (96225759738303620897964757888974989095039241336342828665998496046084613152) (481053001958927314786405325593615045624203239448583689555322838820477430635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P01LogH3 = N3.frac (2758948494147495359747792831316121886495684327005) (19309326530216036055565291421463941702330042015823) := rfl
  have hInt19 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19309326530216036055565291421463941702330042015823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96210600391785462957281065118723009124840647889716737911064567764095486127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1098922038618348427681 : Int) * (2758948494147495359747792831316121886495684327005 : Int) * (96210600391785462957281065118723009124840647889716737911064567764095486127 : Int) = (3031869303631588136738554050395994039718689325218150986785656397825405 : Int) * 4982597411734226976479649 * 19309326530216036055565291421463941702330042015823 := rfl
  have hBridge23 : ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH3) = N3.frac (3031869303631588136738554050395994039718689325218150986785656397825405) (96210600391785462957281065118723009124840647889716737911064567764095486127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96210600391785462957281065118723009124840647889716737911064567764095486127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (481053001958927314786405325593615045624203239448583689555322838820477430635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96210600391785462957281065118723009124840647889716737911064567764095486127 + (3031869303631588136738554050395994039718689325218150986785656397825405 : Int) * 5) * (481053001958927314786405325593615045624203239448583689555322838820477430635 : Int) = (96225759738303620897964757888974989095039241336342828665998496046084613152 : Int) * 5 * 96210600391785462957281065118723009124840647889716737911064567764095486127 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH3)) = N3.frac (96225759738303620897964757888974989095039241336342828665998496046084613152) (481053001958927314786405325593615045624203239448583689555322838820477430635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (481053001958927314786405325593615045624203239448583689555322838820477430635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481053001958927314786405325593615045624203239448583689555322838820477430635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96225759738303620897964757888974989095039241336342828665998496046084613152 : Int) * 481053001958927314786405325593615045624203239448583689555322838820477430635 = (96225759738303620897964757888974989095039241336342828665998496046084613152 : Int) * 481053001958927314786405325593615045624203239448583689555322838820477430635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH3)) = q11EdgeS001G004082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 2 3 q11EdgeS001G004082P01LogH3 q11EdgeS001G004082P01LogH2 q11EdgeS001G004082P01LogH3_exact hBridge32
theorem q11EdgeS001G004082P01LogH1_exact : hsum (q11EdgeS001G004082P01LogY ^ 2) 1 5 = q11EdgeS001G004082P01LogH1 := by
  have hBridge1 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt2 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge6 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge8 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogH1 = N3.frac (799070225430569635391205581598263427970348228386297225715208409057795741865841004917564489295676217) (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P01LogH2 = N3.frac (96225759738303620897964757888974989095039241336342828665998496046084613152) (481053001958927314786405325593615045624203239448583689555322838820477430635) := rfl
  have hInt19 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (481053001958927314786405325593615045624203239448583689555322838820477430635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1098922038618348427681 : Int) * (96225759738303620897964757888974989095039241336342828665998496046084613152 : Int) * (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 : Int) = (105744608059216008976560539803974574120945824050959340701646577968298389741444559634826333460512 : Int) * 4982597411734226976479649 * 481053001958927314786405325593615045624203239448583689555322838820477430635 := rfl
  have hBridge23 : ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH2) = N3.frac (105744608059216008976560539803974574120945824050959340701646577968298389741444559634826333460512) (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 + (105744608059216008976560539803974574120945824050959340701646577968298389741444559634826333460512 : Int) * 3) * (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 : Int) = (799070225430569635391205581598263427970348228386297225715208409057795741865841004917564489295676217 : Int) * 3 * 2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH2)) = N3.frac (799070225430569635391205581598263427970348228386297225715208409057795741865841004917564489295676217) (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (799070225430569635391205581598263427970348228386297225715208409057795741865841004917564489295676217 : Int) * 2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 = (799070225430569635391205581598263427970348228386297225715208409057795741865841004917564489295676217 : Int) * 2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH2)) = q11EdgeS001G004082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 1 4 q11EdgeS001G004082P01LogH2 q11EdgeS001G004082P01LogH1 q11EdgeS001G004082P01LogH2_exact hBridge32
theorem q11EdgeS001G004082P01LogH0_exact : hsum (q11EdgeS001G004082P01LogY ^ 2) 0 6 = q11EdgeS001G004082P01LogH0 := by
  have hBridge1 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt2 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge6 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge8 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P01LogH0 = N3.frac (11943633178522591908438815331365743236040173318625216266308038550359253870191295855674184879445321990604271269145959258225412) (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P01LogH1 = N3.frac (799070225430569635391205581598263427970348228386297225715208409057795741865841004917564489295676217) (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115) := rfl
  have hInt19 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1098922038618348427681 : Int) * (799070225430569635391205581598263427970348228386297225715208409057795741865841004917564489295676217 : Int) * (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 : Int) = (878115881129384828726715520283272366242358616393469222669413613883062036869049395346377721206746683949671389893616162777 : Int) * 4982597411734226976479649 * 2396893442467531258146687063175378360188681847686738799123520287439482330428298681073788988886647115 := rfl
  have hBridge23 : ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH1) = N3.frac (878115881129384828726715520283272366242358616393469222669413613883062036869049395346377721206746683949671389893616162777) (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 + (878115881129384828726715520283272366242358616393469222669413613883062036869049395346377721206746683949671389893616162777 : Int) * 1) * (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 : Int) = (11943633178522591908438815331365743236040173318625216266308038550359253870191295855674184879445321990604271269145959258225412 : Int) * 1 * 11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH1)) = N3.frac (11943633178522591908438815331365743236040173318625216266308038550359253870191295855674184879445321990604271269145959258225412) (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11943633178522591908438815331365743236040173318625216266308038550359253870191295855674184879445321990604271269145959258225412 : Int) * 11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 = (11943633178522591908438815331365743236040173318625216266308038550359253870191295855674184879445321990604271269145959258225412 : Int) * 11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P01LogY ^ 2) * q11EdgeS001G004082P01LogH1)) = q11EdgeS001G004082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 0 5 q11EdgeS001G004082P01LogH1 q11EdgeS001G004082P01LogH0 q11EdgeS001G004082P01LogH1_exact hBridge32
theorem q11EdgeS001G004082P01LogP0_exact : (q11EdgeS001G004082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P01LogP0 := by
  have hBridge1 : q11EdgeS001G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P01LogP1_exact : (q11EdgeS001G004082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P01LogP1 := by
  have hBridge1 : q11EdgeS001G004082P01LogP1 = N3.frac (1098922038618348427681) (4982597411734226976479649) := rfl
  have hBridge2 : q11EdgeS001G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt4 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge8 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge10 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1098922038618348427681 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 1 * 4982597411734226976479649 := rfl
  have hBridge15 : (q11EdgeS001G004082P01LogP0 * (q11EdgeS001G004082P01LogY ^ 2)) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1098922038618348427681 : Int) * 4982597411734226976479649 = (1098922038618348427681 : Int) * 4982597411734226976479649 := rfl
  have hBridge19 : (q11EdgeS001G004082P01LogP0 * (q11EdgeS001G004082P01LogY ^ 2)) = q11EdgeS001G004082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 0 q11EdgeS001G004082P01LogP0 q11EdgeS001G004082P01LogP1 q11EdgeS001G004082P01LogP0_exact hBridge19
theorem q11EdgeS001G004082P01LogP2_exact : (q11EdgeS001G004082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P01LogP2 := by
  have hBridge1 : q11EdgeS001G004082P01LogP2 = N3.frac (1207629646961106873064955045771564887037761) (24826276967420617785726803256167925045852911163201) := rfl
  have hBridge2 : q11EdgeS001G004082P01LogP1 = N3.frac (1098922038618348427681) (4982597411734226976479649) := rfl
  have hBridge3 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt4 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge8 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge10 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge9.trans hBridge8
  have hInt11 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24826276967420617785726803256167925045852911163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1098922038618348427681 : Int) * (1098922038618348427681 : Int) * (24826276967420617785726803256167925045852911163201 : Int) = (1207629646961106873064955045771564887037761 : Int) * 4982597411734226976479649 * 4982597411734226976479649 := rfl
  have hBridge15 : (q11EdgeS001G004082P01LogP1 * (q11EdgeS001G004082P01LogY ^ 2)) = N3.frac (1207629646961106873064955045771564887037761) (24826276967420617785726803256167925045852911163201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24826276967420617785726803256167925045852911163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24826276967420617785726803256167925045852911163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1207629646961106873064955045771564887037761 : Int) * 24826276967420617785726803256167925045852911163201 = (1207629646961106873064955045771564887037761 : Int) * 24826276967420617785726803256167925045852911163201 := rfl
  have hBridge19 : (q11EdgeS001G004082P01LogP1 * (q11EdgeS001G004082P01LogY ^ 2)) = q11EdgeS001G004082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 1 q11EdgeS001G004082P01LogP1 q11EdgeS001G004082P01LogP2 q11EdgeS001G004082P01LogP1_exact hBridge19
theorem q11EdgeS001G004082P01LogP3_exact : (q11EdgeS001G004082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P01LogP3 := by
  have hBridge1 : q11EdgeS001G004082P01LogP3 = N3.frac (1327090833534455965103709259996788770048570636475585892024662241) (123699343360867023802218512295501011731937975858207234457083015696694196449) := rfl
  have hBridge2 : q11EdgeS001G004082P01LogP2 = N3.frac (1207629646961106873064955045771564887037761) (24826276967420617785726803256167925045852911163201) := rfl
  have hBridge3 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt4 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge8 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge10 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge9.trans hBridge8
  have hInt11 : (24826276967420617785726803256167925045852911163201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123699343360867023802218512295501011731937975858207234457083015696694196449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1207629646961106873064955045771564887037761 : Int) * (1098922038618348427681 : Int) * (123699343360867023802218512295501011731937975858207234457083015696694196449 : Int) = (1327090833534455965103709259996788770048570636475585892024662241 : Int) * 24826276967420617785726803256167925045852911163201 * 4982597411734226976479649 := rfl
  have hBridge15 : (q11EdgeS001G004082P01LogP2 * (q11EdgeS001G004082P01LogY ^ 2)) = N3.frac (1327090833534455965103709259996788770048570636475585892024662241) (123699343360867023802218512295501011731937975858207234457083015696694196449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123699343360867023802218512295501011731937975858207234457083015696694196449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123699343360867023802218512295501011731937975858207234457083015696694196449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1327090833534455965103709259996788770048570636475585892024662241 : Int) * 123699343360867023802218512295501011731937975858207234457083015696694196449 = (1327090833534455965103709259996788770048570636475585892024662241 : Int) * 123699343360867023802218512295501011731937975858207234457083015696694196449 := rfl
  have hBridge19 : (q11EdgeS001G004082P01LogP2 * (q11EdgeS001G004082P01LogY ^ 2)) = q11EdgeS001G004082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 2 q11EdgeS001G004082P01LogP2 q11EdgeS001G004082P01LogP3 q11EdgeS001G004082P01LogP2_exact hBridge19
theorem q11EdgeS001G004082P01LogP4_exact : (q11EdgeS001G004082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P01LogP4 := by
  have hBridge1 : q11EdgeS001G004082P01LogP4 = N3.frac (1458369364219407622698923615314753013657262969891319504773933739818082892397439893121) (616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401) := rfl
  have hBridge2 : q11EdgeS001G004082P01LogP3 = N3.frac (1327090833534455965103709259996788770048570636475585892024662241) (123699343360867023802218512295501011731937975858207234457083015696694196449) := rfl
  have hBridge3 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt4 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge8 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge10 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge9.trans hBridge8
  have hInt11 : (123699343360867023802218512295501011731937975858207234457083015696694196449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1327090833534455965103709259996788770048570636475585892024662241 : Int) * (1098922038618348427681 : Int) * (616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401 : Int) = (1458369364219407622698923615314753013657262969891319504773933739818082892397439893121 : Int) * 123699343360867023802218512295501011731937975858207234457083015696694196449 * 4982597411734226976479649 := rfl
  have hBridge15 : (q11EdgeS001G004082P01LogP3 * (q11EdgeS001G004082P01LogY ^ 2)) = N3.frac (1458369364219407622698923615314753013657262969891319504773933739818082892397439893121) (616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1458369364219407622698923615314753013657262969891319504773933739818082892397439893121 : Int) * 616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401 = (1458369364219407622698923615314753013657262969891319504773933739818082892397439893121 : Int) * 616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401 := rfl
  have hBridge19 : (q11EdgeS001G004082P01LogP3 * (q11EdgeS001G004082P01LogY ^ 2)) = q11EdgeS001G004082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 3 q11EdgeS001G004082P01LogP3 q11EdgeS001G004082P01LogP4 q11EdgeS001G004082P01LogP3_exact hBridge19
theorem q11EdgeS001G004082P01LogP5_exact : (q11EdgeS001G004082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P01LogP5 := by
  have hBridge1 : q11EdgeS001G004082P01LogP5 = N3.frac (1602634234786536107232246523149121896415878874292726345553563853865218902736117052816713167059075037882401) (3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249) := rfl
  have hBridge2 : q11EdgeS001G004082P01LogP4 = N3.frac (1458369364219407622698923615314753013657262969891319504773933739818082892397439893121) (616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401) := rfl
  have hBridge3 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt4 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge8 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge10 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge9.trans hBridge8
  have hInt11 : (616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1458369364219407622698923615314753013657262969891319504773933739818082892397439893121 : Int) * (1098922038618348427681 : Int) * (3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249 : Int) = (1602634234786536107232246523149121896415878874292726345553563853865218902736117052816713167059075037882401 : Int) * 616344028063079466380576673387954435477089617976589976917476645341581170681562517990402882856566401 * 4982597411734226976479649 := rfl
  have hBridge15 : (q11EdgeS001G004082P01LogP4 * (q11EdgeS001G004082P01LogY ^ 2)) = N3.frac (1602634234786536107232246523149121896415878874292726345553563853865218902736117052816713167059075037882401) (3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602634234786536107232246523149121896415878874292726345553563853865218902736117052816713167059075037882401 : Int) * 3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249 = (1602634234786536107232246523149121896415878874292726345553563853865218902736117052816713167059075037882401 : Int) * 3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249 := rfl
  have hBridge19 : (q11EdgeS001G004082P01LogP4 * (q11EdgeS001G004082P01LogY ^ 2)) = q11EdgeS001G004082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 4 q11EdgeS001G004082P01LogP4 q11EdgeS001G004082P01LogP5 q11EdgeS001G004082P01LogP4_exact hBridge19
theorem q11EdgeS001G004082P01LogP6_exact : (q11EdgeS001G004082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P01LogP6 := by
  have hBridge1 : q11EdgeS001G004082P01LogP6 = N3.frac (1761170080451177113148244085112841262610401001443476295432666215160551828514490490887654122466379426154004243770016170131142081) (15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601) := rfl
  have hBridge2 : q11EdgeS001G004082P01LogP5 = N3.frac (1602634234786536107232246523149121896415878874292726345553563853865218902736117052816713167059075037882401) (3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249) := rfl
  have hBridge3 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hInt4 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge8 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge10 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge9.trans hBridge8
  have hInt11 : (3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1602634234786536107232246523149121896415878874292726345553563853865218902736117052816713167059075037882401 : Int) * (1098922038618348427681 : Int) * (15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601 : Int) = (1761170080451177113148244085112841262610401001443476295432666215160551828514490490887654122466379426154004243770016170131142081 : Int) * 3070994158964947506071165644074546847801867961145125862107666349448809636382566893043129900443343919865225553708702593673249 * 4982597411734226976479649 := rfl
  have hBridge15 : (q11EdgeS001G004082P01LogP5 * (q11EdgeS001G004082P01LogY ^ 2)) = N3.frac (1761170080451177113148244085112841262610401001443476295432666215160551828514490490887654122466379426154004243770016170131142081) (15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1761170080451177113148244085112841262610401001443476295432666215160551828514490490887654122466379426154004243770016170131142081 : Int) * 15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601 = (1761170080451177113148244085112841262610401001443476295432666215160551828514490490887654122466379426154004243770016170131142081 : Int) * 15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601 := rfl
  have hBridge19 : (q11EdgeS001G004082P01LogP5 * (q11EdgeS001G004082P01LogY ^ 2)) = q11EdgeS001G004082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01LogY ^ 2) 5 q11EdgeS001G004082P01LogP5 q11EdgeS001G004082P01LogP6 q11EdgeS001G004082P01LogP5_exact hBridge19
def q11EdgeS001G004082P01LogPositive : QI := ⟨((778453426733 : Rat) / 549755813888), ((389226713367 : Rat) / 274877906944)⟩
theorem q11EdgeS001G004082P01LogPositive_exact : logPos q11EdgeS001G004082P01LogArgument q11EdgeS001G004082P01LogK = q11EdgeS001G004082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P01LogArgument q11EdgeS001G004082P01LogK q11EdgeS001G004082P01LogDown q11EdgeS001G004082P01LogUp q11EdgeS001G004082P01LogY q11EdgeS001G004082P01LogH0 q11EdgeS001G004082P01LogP6 q11EdgeS001G004082P01LogPositive
    q11EdgeS001G004082P01LogDown_exact q11EdgeS001G004082P01LogUp_exact q11EdgeS001G004082P01LogY_exact q11EdgeS001G004082P01LogH0_exact q11EdgeS001G004082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P01LogDown = N3.frac (1132661620817) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P01LogUp = N3.frac (566330810409) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082P01LogY = N3.frac (33149993041) (2232173248593) := rfl
  have hBridge7 : q11EdgeS001G004082P01LogH0 = N3.frac (11943633178522591908438815331365743236040173318625216266308038550359253870191295855674184879445321990604271269145959258225412) (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635) := rfl
  have hBridge8 : q11EdgeS001G004082P01LogP6 = N3.frac (1761170080451177113148244085112841262610401001443476295432666215160551828514490490887654122466379426154004243770016170131142081) (15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1132661620817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1132661620816 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2232173248593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232173248592 rfl
  have hInt15 : (0 : Int) * 2232173248593 ≤ (33149993041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33149993041 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G004082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33149993041 : Int) * (11943633178522591908438815331365743236040173318625216266308038550359253870191295855674184879445321990604271269145959258225412 : Int) * (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 : Int) = (395931356752280632426029637409058497300524565908859794915231480706768993846793774954371369116959847928535859957064787423441929809357892 : Int) * 2232173248593 * 11942755062641462523610088615845459963673930960008822797085369136745370808154426806278838501724115243920321597756065642062635 := rfl
  have hBridge21 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0) = N3.frac (395931356752280632426029637409058497300524565908859794915231480706768993846793774954371369116959847928535859957064787423441929809357892) (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (395931356752280632426029637409058497300524565908859794915231480706768993846793774954371369116959847928535859957064787423441929809357892 : Int) * (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 : Int) = (791862713504561264852059274818116994601049131817719589830462961413537987693587549908742738233919695857071719914129574846883859618715784 : Int) * 1 * 26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) = N3.frac (791862713504561264852059274818116994601049131817719589830462961413537987693587549908742738233919695857071719914129574846883859618715784) (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34155660455052824351210990823197454115447058365788712939456330915940606926514089098069627136585697922001746968832459686262801021764215277512667319553794850341393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33149993041 : Int) * (1761170080451177113148244085112841262610401001443476295432666215160551828514490490887654122466379426154004243770016170131142081 : Int) * (34155660455052824351210990823197454115447058365788712939456330915940606926514089098069627136585697922001746968832459686262801021764215277512667319553794850341393 : Int) = (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321 : Int) * 2232173248593 * 15301527547909676639624592694652736312839273724812162797070990780585463496078468029778616715563727699362005992068403345082217309205230835717804209601 := rfl
  have hBridge31 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) = N3.frac (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321) (34155660455052824351210990823197454115447058365788712939456330915940606926514089098069627136585697922001746968832459686262801021764215277512667319553794850341393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2232173248593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (33149993041 : Int) * (33149993041 : Int) * (4982597411734226976479649 : Int) = (1098922038618348427681 : Int) * 2232173248593 * 2232173248593 := rfl
  have hBridge36 : (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) = N3.frac (1098922038618348427681) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G004082P01LogY ^ 2) = (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogY) := pow_two q11EdgeS001G004082P01LogY
  have hBridge38 : (q11EdgeS001G004082P01LogY ^ 2) = N3.frac (1098922038618348427681) (4982597411734226976479649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4982597411734226976479649 - (1098922038618348427681 : Int) * 1) * (4982597411734226976479649 : Int) = (4981498489695608628051968 : Int) * 1 * 4982597411734226976479649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2)) = N3.frac (4981498489695608628051968) (4982597411734226976479649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34155660455052824351210990823197454115447058365788712939456330915940606926514089098069627136585697922001746968832459686262801021764215277512667319553794850341393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4982597411734226976479649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34148127354359353182398794619598112192632467435589370961794326959333585672431021877456924926491757856598213621063956875908948416704866495474547560696573094526976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4981498489695608628051968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321 : Int) * 4982597411734226976479649 * (34148127354359353182398794619598112192632467435589370961794326959333585672431021877456924926491757856598213621063956875908948416704866495474547560696573094526976 : Int) = (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321 : Int) * 34155660455052824351210990823197454115447058365788712939456330915940606926514089098069627136585697922001746968832459686262801021764215277512667319553794850341393 * (4981498489695608628051968 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))) = N3.frac (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321) (34148127354359353182398794619598112192632467435589370961794326959333585672431021877456924926491757856598213621063956875908948416704866495474547560696573094526976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34148127354359353182398794619598112192632467435589370961794326959333585672431021877456924926491757856598213621063956875908948416704866495474547560696573094526976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321 : Int) * (17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488 : Int) = (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321 : Int) * 1 * 34148127354359353182398794619598112192632467435589370961794326959333585672431021877456924926491757856598213621063956875908948416704866495474547560696573094526976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2)))) = N3.frac (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321) (17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G004082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G004082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G004082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G004082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((566330810409 : Int) * 1099511627776 - (1132661620817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G004082P01LogUp - q11EdgeS001G004082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132661620817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1132661620817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1132661620817 : Int) = (1 : Int) * 1099511627776 * (1132661620817 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G004082P01LogUp - q11EdgeS001G004082P01LogDown) / q11EdgeS001G004082P01LogDown) = N3.frac (1) (1132661620817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((791862713504561264852059274818116994601049131817719589830462961413537987693587549908742738233919695857071719914129574846883859618715784 : Int) * 17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488 - (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321 : Int) * 26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555) * (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) = (17750983101161572670464910036110008692578441117687995657902085763038273632594475137197882768850147475223949016873713219170325255541237004243106598089335353341869 : Int) * 26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 * 17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) = N3.frac (17750983101161572670464910036110008692578441117687995657902085763038273632594475137197882768850147475223949016873713219170325255541237004243106598089335353341869) (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G004082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17750983101161572670464910036110008692578441117687995657902085763038273632594475137197882768850147475223949016873713219170325255541237004243106598089335353341869 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080) * (56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 : Int) = (80698940276987660050990257377491554249264844649663209426136333151977652028451836956915308955188328195203988212544024891258333694996650069392953011309638096080483534125811271197 : Int) * 597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) + ((q11EdgeS001G004082P01LogK : Rat) * L2.lo)) = N3.frac (80698940276987660050990257377491554249264844649663209426136333151977652028451836956915308955188328195203988212544024891258333694996650069392953011309638096080483534125811271197) (56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((791862713504561264852059274818116994601049131817719589830462961413537987693587549908742738233919695857071719914129574846883859618715784 : Int) * 17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488 + (58382775910973931441122761022860099555272446692070670148441345116648101812975185140586408072575439733470814075260503644304832042532258321 : Int) * 26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555) * (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) = (17750983101161572670468996830423776867779319710959595864870954834306718579504866031356048135977055738183790065438793499951668212526505239498207936332312611424339 : Int) * 26658298365326890612943395467700367182364358242389293150911725277919494403892456658985276828184323155470336853712457263413504313131622555 * 17074063677179676591199397309799056096316233717794685480897163479666792836215510938728462463245878928299106810531978437954474208352433247737273780348286547263488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) = N3.frac (17750983101161572670468996830423776867779319710959595864870954834306718579504866031356048135977055738183790065438793499951668212526505239498207936332312611424339) (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132661620817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17750983101161572670468996830423776867779319710959595864870954834306718579504866031356048135977055738183790065438793499951668212526505239498207936332312611424339 : Int) * 1132661620817 + (1 : Int) * 597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080) * (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) = (17750983101689172632998176119915054436033634878897653735956425807671712562923442238444769056585287518895738615129041478224019885464708337173419384628898161002579 : Int) * 597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 * 1132661620817 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) + ((q11EdgeS001G004082P01LogUp - q11EdgeS001G004082P01LogDown) / q11EdgeS001G004082P01LogDown)) = N3.frac (17750983101689172632998176119915054436033634878897653735956425807671712562923442238444769056585287518895738615129041478224019885464708337173419384628898161002579) (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G004082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17750983101689172632998176119915054436033634878897653735956425807671712562923442238444769056585287518895738615129041478224019885464708337173419384628898161002579 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080) * (56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 : Int) = (80698940277037975904464726613980623530350731754927452743244151412635827202591982119957717115042284971764083233856980726985513423186186147234437651538313283668442744008965192163 : Int) * 597592228701288680691978905842966963371068180122813991831400721788337749267542882855496186213605762490468738368619245328406597292335163670804582312190029154222080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) + ((q11EdgeS001G004082P01LogUp - q11EdgeS001G004082P01LogDown) / q11EdgeS001G004082P01LogDown)) + ((q11EdgeS001G004082P01LogK : Rat) * L2.hi)) = N3.frac (80698940277037975904464726613980623530350731754927452743244151412635827202591982119957717115042284971764083233856980726985513423186186147234437651538313283668442744008965192163) (56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556906853466 : Int) * 56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 ≤ (80698940276987660050990257377491554249264844649663209426136333151977652028451836956915308955188328195203988212544024891258333694996650069392953011309638096080483534125811271197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16151372314301998312172167366592502675872762130225879520840569856324781607173896780660486123850846926717058028104578504305083804896858136294303375515820783835995970381253967872 rfl
  have hInt114 : (80698940276987660050990257377491554249264844649663209426136333151977652028451836956915308955188328195203988212544024891258333694996650069392953011309638096080483534125811271197 : Int) * 1099511627776 < ((1556906853466 : Int)+1) * 56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40839463705336891066564224258141132594347820843522708262152815629165802696447670264121788714940596181886299131378305457220508740835178804357073569234967824164004029618746032127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) + ((q11EdgeS001G004082P01LogK : Rat) * L2.lo))) = N3.frac (1556906853466) 1099511627776 := root129_rdn_cert (1556906853466 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556906853468 : Int)-1) * 56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 < (80698940277037975904464726613980623530350731754927452743244151412635827202591982119957717115042284971764083233856980726985513423186186147234437651538313283668442744008965192163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14483402251315484403168236219840687375709007358624296010094431211417466669243442095887041114995402587155184527011534130165537656934242473975314807584214212353390372464768319487 rfl
  have hInt118 : (80698940277037975904464726613980623530350731754927452743244151412635827202591982119957717115042284971764083233856980726985513423186186147234437651538313283668442744008965192163 : Int) * 1099511627776 ≤ (1556906853468 : Int) * 56990836019638889378736391624733635270220582973748587782993385485490584303621567044782274838791443108603357159482883961525592545732036940651376944750788608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42507433768323404975568155404892947894511575615124291772898954274073117634378124948895233723796040521448172632471349831360054888797794466676062137166574395646609627535231680512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) + ((q11EdgeS001G004082P01LogUp - q11EdgeS001G004082P01LogDown) / q11EdgeS001G004082P01LogDown)) + ((q11EdgeS001G004082P01LogK : Rat) * L2.hi))) = N3.frac (1556906853468) 1099511627776 := root129_rup_cert (1556906853468 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G004082P01LogPositive.lo = N3.frac (778453426733) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G004082P01LogPositive.hi = N3.frac (389226713367) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556906853466 : Int) * 549755813888 = (778453426733 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) + ((q11EdgeS001G004082P01LogK : Rat) * L2.lo))) = q11EdgeS001G004082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556906853468 : Int) * 274877906944 = (389226713367 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P01LogY * q11EdgeS001G004082P01LogP6) / ((1 : Rat) - (q11EdgeS001G004082P01LogY ^ 2))))) + ((q11EdgeS001G004082P01LogUp - q11EdgeS001G004082P01LogDown) / q11EdgeS001G004082P01LogDown)) + ((q11EdgeS001G004082P01LogK : Rat) * L2.hi))) = q11EdgeS001G004082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G004082P01LogValue : QI := ⟨((778453426733 : Rat) / 549755813888), ((389226713367 : Rat) / 274877906944)⟩
theorem q11EdgeS001G004082P01LogValue_exact : logI q11EdgeS001G004082P01LogArgument = q11EdgeS001G004082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P01LogArgument q11EdgeS001G004082P01LogK q11EdgeS001G004082P01LogPositive q11EdgeS001G004082P01LogValue q11EdgeS001G004082P01LogK_exact q11EdgeS001G004082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P01LogArgument = N3.frac (100835264968460399466328080843147407028049) (24471021239932870023704950042414506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24471021239932870023704950042414506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24471021239932870023704950042414506249999 rfl
  have hInt7 : (0 : Int) * 24471021239932870023704950042414506250000 < (100835264968460399466328080843147407028049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100835264968460399466328080843147407028048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P01LogPositive.lo = N3.frac (778453426733) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G004082P01LogPositive.hi = N3.frac (389226713367) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G004082P01LogValue.lo = N3.frac (778453426733) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G004082P01LogValue.hi = N3.frac (389226713367) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (778453426733 : Int) * 549755813888 = (778453426733 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G004082P01LogPositive.lo = q11EdgeS001G004082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (389226713367 : Int) * 274877906944 = (389226713367 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G004082P01LogPositive.hi = q11EdgeS001G004082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P01AtanMagnitude : Rat := ((317310578631853466743 : Rat) / 12217268793750000000)
def q11EdgeS001G004082P01AtanReduced : Rat := ((12217268793750000000 : Rat) / 317310578631853466743)
def q11EdgeS001G004082P01AtanRatio : Rat := ((12217268793750000000 : Rat) / 317310578631853466743)
def q11EdgeS001G004082P01AtanDown : Rat := ((42334009651 : Rat) / 1099511627776)
def q11EdgeS001G004082P01AtanUp : Rat := ((10583502413 : Rat) / 274877906944)
def q11EdgeS001G004082P01AtanIndex : Nat := 0
theorem q11EdgeS001G004082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P01AtanArgument = q11EdgeS001G004082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P01AtanArgument = N3.frac (317310578631853466743) (12217268793750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12217268793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217268793749999999 rfl
  have hInt5 : (0 : Int) * 12217268793750000000 ≤ (317310578631853466743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317310578631853466743 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P01AtanMagnitude = N3.frac (317310578631853466743) (12217268793750000000) := rfl
  have hInt8 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317310578631853466743 : Int) * 12217268793750000000 = (317310578631853466743 : Int) * 12217268793750000000 := rfl
  have hBridge11 : q11EdgeS001G004082P01AtanArgument = q11EdgeS001G004082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P01AtanMagnitude = q11EdgeS001G004082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P01AtanMagnitude = N3.frac (317310578631853466743) (12217268793750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12217268793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217268793749999999 rfl
  have hInt5 : (1 : Int) * 12217268793750000000 < (317310578631853466743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305093309838103466742 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12217268793750000000 * (317310578631853466743 : Int) = (12217268793750000000 : Int) * 1 * (317310578631853466743 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P01AtanMagnitude) = N3.frac (12217268793750000000) (317310578631853466743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P01AtanReduced = N3.frac (12217268793750000000) (317310578631853466743) := rfl
  have hInt14 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12217268793750000000 : Int) * 317310578631853466743 = (12217268793750000000 : Int) * 317310578631853466743 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P01AtanMagnitude) = q11EdgeS001G004082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P01AtanIndex_exact : atIdx q11EdgeS001G004082P01AtanReduced = q11EdgeS001G004082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P01AtanReduced = N3.frac (12217268793750000000) (317310578631853466743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317310578631853466743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317310578631853466742 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12217268793750000000 : Int) * 8 < (1 : Int) * 317310578631853466743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219572428281853466742 rfl
  have hBridge13 : q11EdgeS001G004082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P01AtanIndex]
theorem q11EdgeS001G004082P01AtanRatio_exact : (q11EdgeS001G004082P01AtanReduced - (q11EdgeS001G004082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P01AtanReduced * ((q11EdgeS001G004082P01AtanIndex : Rat) / 4)) = q11EdgeS001G004082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P01AtanReduced = N3.frac (12217268793750000000) (317310578631853466743) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12217268793750000000 : Int) * 1 - (0 : Int) * 317310578631853466743) * (317310578631853466743 : Int) = (12217268793750000000 : Int) * 317310578631853466743 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P01AtanReduced - ((q11EdgeS001G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12217268793750000000) (317310578631853466743) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12217268793750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317310578631853466743 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P01AtanReduced * ((q11EdgeS001G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P01AtanReduced * ((q11EdgeS001G004082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12217268793750000000 : Int) * 1 * (317310578631853466743 : Int) = (12217268793750000000 : Int) * 317310578631853466743 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P01AtanReduced - ((q11EdgeS001G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P01AtanReduced * ((q11EdgeS001G004082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12217268793750000000) (317310578631853466743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P01AtanRatio = N3.frac (12217268793750000000) (317310578631853466743) := rfl
  have hInt35 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317310578631853466743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12217268793750000000 : Int) * 317310578631853466743 = (12217268793750000000 : Int) * 317310578631853466743 := rfl
  have hBridge38 : ((q11EdgeS001G004082P01AtanReduced - ((q11EdgeS001G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P01AtanReduced * ((q11EdgeS001G004082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P01AtanDown_exact : rdn q11EdgeS001G004082P01AtanRatio = q11EdgeS001G004082P01AtanDown := by
  have hBridge1 : q11EdgeS001G004082P01AtanRatio = N3.frac (12217268793750000000) (317310578631853466743) := rfl
  have hInt2 : 0 < (317310578631853466743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42334009651 : Int) * 317310578631853466743 ≤ (12217268793750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227711478084030463307 rfl
  have hInt4 : (12217268793750000000 : Int) * 1099511627776 < ((42334009651 : Int)+1) * 317310578631853466743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89599100547823003435 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P01AtanRatio) = N3.frac (42334009651) 1099511627776 := root129_rdn_cert (42334009651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42334009651 : Int) * 1099511627776 = (42334009651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P01AtanRatio) = q11EdgeS001G004082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P01AtanUp_exact : rup q11EdgeS001G004082P01AtanRatio = q11EdgeS001G004082P01AtanUp := by
  have hBridge1 : q11EdgeS001G004082P01AtanRatio = N3.frac (12217268793750000000) (317310578631853466743) := rfl
  have hInt2 : 0 < (317310578631853466743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42334009652 : Int)-1) * 317310578631853466743 < (12217268793750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227711478084030463306 rfl
  have hInt4 : (12217268793750000000 : Int) * 1099511627776 ≤ (42334009652 : Int) * 317310578631853466743 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89599100547823003436 rfl
  have hBridge5 : (rup q11EdgeS001G004082P01AtanRatio) = N3.frac (42334009652) 1099511627776 := root129_rup_cert (42334009652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P01AtanUp = N3.frac (10583502413) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42334009652 : Int) * 274877906944 = (10583502413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P01AtanRatio) = q11EdgeS001G004082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P01AtanH0 : Rat := ((8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G004082P01AtanH1 : Rat := ((2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G004082P01AtanH2 : Rat := ((1223129976777588096118960805096114235843915401283566035013456254168624528093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G004082P01AtanH3 : Rat := ((144522036349718624097774883894092585154641204092335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G004082P01AtanH4 : Rat := ((13282054500402742271491727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G004082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P01AtanP1 : Rat := ((1792168373130961141801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082P01AtanP2 : Rat := ((3211867477650875961872591740207821629523601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082P01AtanP3 : Rat := ((5756207312133814066800669337556149128042258650904528198637145401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082P01AtanP4 : Rat := ((10316092693991400196422978373888242522466266942393788020785580565009324866806216007201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082P01AtanP5 : Rat := ((18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082P01AtanP6 : Rat := ((33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082P01AtanH6_exact : hsum (-q11EdgeS001G004082P01AtanDown ^ 2) 6 0 = q11EdgeS001G004082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge8 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (-1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P01AtanH5_exact : hsum (-q11EdgeS001G004082P01AtanDown ^ 2) 5 1 = q11EdgeS001G004082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge8 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (-1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1792168373130961141801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH6)) = q11EdgeS001G004082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P01AtanDown ^ 2) 5 0 q11EdgeS001G004082P01AtanH6 q11EdgeS001G004082P01AtanH5 q11EdgeS001G004082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5dd1c22e758034ce : q11EdgeS001G004082P01AtanH4 = N3.frac (13282054500402742271491727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanH4_exact : hsum (-q11EdgeS001G004082P01AtanDown ^ 2) 4 2 = q11EdgeS001G004082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge8 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (-1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P01AtanH4 = N3.frac (13282054500402742271491727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5dd1c22e758034ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1792168373130961141801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1792168373130961141801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH5) = N3.frac (-1792168373130961141801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1792168373130961141801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282054500402742271491727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH5)) = N3.frac (13282054500402742271491727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282054500402742271491727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282054500402742271491727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH5)) = q11EdgeS001G004082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P01AtanDown ^ 2) 4 1 q11EdgeS001G004082P01AtanH5 q11EdgeS001G004082P01AtanH4 q11EdgeS001G004082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2cff3e967c6cee9 : q11EdgeS001G004082P01AtanH3 = N3.frac (144522036349718624097774883894092585154641204092335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanH3_exact : hsum (-q11EdgeS001G004082P01AtanDown ^ 2) 3 3 = q11EdgeS001G004082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge8 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (-1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P01AtanH3 = N3.frac (144522036349718624097774883894092585154641204092335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2cff3e967c6cee9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P01AtanH4 = N3.frac (13282054500402742271491727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5dd1c22e758034ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1792168373130961141801 : Int) * (13282054500402742271491727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23803678005823543484273506402776255899445380327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH4) = N3.frac (-23803678005823543484273506402776255899445380327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23803678005823543484273506402776255899445380327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144522036349718624097774883894092585154641204092335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH4)) = N3.frac (144522036349718624097774883894092585154641204092335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144522036349718624097774883894092585154641204092335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144522036349718624097774883894092585154641204092335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH4)) = q11EdgeS001G004082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P01AtanDown ^ 2) 3 2 q11EdgeS001G004082P01AtanH4 q11EdgeS001G004082P01AtanH3 q11EdgeS001G004082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41b54fe1c6b7846c : q11EdgeS001G004082P01AtanH2 = N3.frac (1223129976777588096118960805096114235843915401283566035013456254168624528093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanH2_exact : hsum (-q11EdgeS001G004082P01AtanDown ^ 2) 2 4 = q11EdgeS001G004082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge8 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (-1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P01AtanH2 = N3.frac (1223129976777588096118960805096114235843915401283566035013456254168624528093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41b54fe1c6b7846c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P01AtanH3 = N3.frac (144522036349718624097774883894092585154641204092335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2cff3e967c6cee9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1792168373130961141801 : Int) * (144522036349718624097774883894092585154641204092335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-259007822766448856452872583745659124906187850247580592963368665432195335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH3) = N3.frac (-259007822766448856452872583745659124906187850247580592963368665432195335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-259007822766448856452872583745659124906187850247580592963368665432195335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223129976777588096118960805096114235843915401283566035013456254168624528093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH3)) = N3.frac (1223129976777588096118960805096114235843915401283566035013456254168624528093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223129976777588096118960805096114235843915401283566035013456254168624528093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223129976777588096118960805096114235843915401283566035013456254168624528093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH3)) = q11EdgeS001G004082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P01AtanDown ^ 2) 2 3 q11EdgeS001G004082P01AtanH3 q11EdgeS001G004082P01AtanH2 q11EdgeS001G004082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e34340f18602d9c7 : q11EdgeS001G004082P01AtanH1 = N3.frac (2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanH1_exact : hsum (-q11EdgeS001G004082P01AtanDown ^ 2) 1 5 = q11EdgeS001G004082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge8 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (-1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P01AtanH1 = N3.frac (2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e34340f18602d9c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P01AtanH2 = N3.frac (1223129976777588096118960805096114235843915401283566035013456254168624528093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41b54fe1c6b7846c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1792168373130961141801 : Int) * (1223129976777588096118960805096114235843915401283566035013456254168624528093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2192054860609200339415509152214478002435481486542460414378671837062402863605612136877714081115493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH2) = N3.frac (-2192054860609200339415509152214478002435481486542460414378671837062402863605612136877714081115493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2192054860609200339415509152214478002435481486542460414378671837062402863605612136877714081115493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH2)) = N3.frac (2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH2)) = q11EdgeS001G004082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P01AtanDown ^ 2) 1 4 q11EdgeS001G004082P01AtanH2 q11EdgeS001G004082P01AtanH1 q11EdgeS001G004082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d0e1bec6dff37b5 : q11EdgeS001G004082P01AtanH0 = N3.frac (8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanH0_exact : hsum (-q11EdgeS001G004082P01AtanDown ^ 2) 0 6 = q11EdgeS001G004082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge8 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (-1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P01AtanH0 = N3.frac (8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d0e1bec6dff37b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P01AtanH1 = N3.frac (2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e34340f18602d9c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1792168373130961141801 : Int) * (2464872971628041944826834561473618214363688241835391488874454385197601380413034223139643496330629787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4417467383537105672194896113740785737054450553141183489258539602057136484063750961462838555464152982780669581714941426387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH1) = N3.frac (-4417467383537105672194896113740785737054450553141183489258539602057136484063750961462838555464152982780669581714941426387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4417467383537105672194896113740785737054450553141183489258539602057136484063750961462838555464152982780669581714941426387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH1)) = N3.frac (8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P01AtanDown ^ 2)) * q11EdgeS001G004082P01AtanH1)) = q11EdgeS001G004082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P01AtanDown ^ 2) 0 5 q11EdgeS001G004082P01AtanH1 q11EdgeS001G004082P01AtanH0 q11EdgeS001G004082P01AtanH1_exact hBridge33
theorem q11EdgeS001G004082P01AtanP0_exact : (q11EdgeS001G004082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c8e8dd7e23b413c : q11EdgeS001G004082P01AtanP1 = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanP1_exact : (q11EdgeS001G004082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P01AtanP1 = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c8e8dd7e23b413c
  have hBridge2 : q11EdgeS001G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge10 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1792168373130961141801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P01AtanP0 * (q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1792168373130961141801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1792168373130961141801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P01AtanP0 * (q11EdgeS001G004082P01AtanDown ^ 2)) = q11EdgeS001G004082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01AtanDown ^ 2) 0 q11EdgeS001G004082P01AtanP0 q11EdgeS001G004082P01AtanP1 q11EdgeS001G004082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a54fc5984d66401 : q11EdgeS001G004082P01AtanP2 = N3.frac (3211867477650875961872591740207821629523601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanP2_exact : (q11EdgeS001G004082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P01AtanP2 = N3.frac (3211867477650875961872591740207821629523601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a54fc5984d66401
  have hBridge2 : q11EdgeS001G004082P01AtanP1 = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c8e8dd7e23b413c
  have hBridge3 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge10 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1792168373130961141801 : Int) * (1792168373130961141801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3211867477650875961872591740207821629523601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P01AtanP1 * (q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (3211867477650875961872591740207821629523601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3211867477650875961872591740207821629523601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3211867477650875961872591740207821629523601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P01AtanP1 * (q11EdgeS001G004082P01AtanDown ^ 2)) = q11EdgeS001G004082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01AtanDown ^ 2) 1 q11EdgeS001G004082P01AtanP1 q11EdgeS001G004082P01AtanP2 q11EdgeS001G004082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c881b314667e42e8 : q11EdgeS001G004082P01AtanP3 = N3.frac (5756207312133814066800669337556149128042258650904528198637145401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanP3_exact : (q11EdgeS001G004082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P01AtanP3 = N3.frac (5756207312133814066800669337556149128042258650904528198637145401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c881b314667e42e8
  have hBridge2 : q11EdgeS001G004082P01AtanP2 = N3.frac (3211867477650875961872591740207821629523601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a54fc5984d66401
  have hBridge3 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge10 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3211867477650875961872591740207821629523601 : Int) * (1792168373130961141801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5756207312133814066800669337556149128042258650904528198637145401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P01AtanP2 * (q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (5756207312133814066800669337556149128042258650904528198637145401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5756207312133814066800669337556149128042258650904528198637145401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5756207312133814066800669337556149128042258650904528198637145401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P01AtanP2 * (q11EdgeS001G004082P01AtanDown ^ 2)) = q11EdgeS001G004082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01AtanDown ^ 2) 2 q11EdgeS001G004082P01AtanP2 q11EdgeS001G004082P01AtanP3 q11EdgeS001G004082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b860634454b4b9d6 : q11EdgeS001G004082P01AtanP4 = N3.frac (10316092693991400196422978373888242522466266942393788020785580565009324866806216007201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanP4_exact : (q11EdgeS001G004082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P01AtanP4 = N3.frac (10316092693991400196422978373888242522466266942393788020785580565009324866806216007201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b860634454b4b9d6
  have hBridge2 : q11EdgeS001G004082P01AtanP3 = N3.frac (5756207312133814066800669337556149128042258650904528198637145401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c881b314667e42e8
  have hBridge3 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge10 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5756207312133814066800669337556149128042258650904528198637145401 : Int) * (1792168373130961141801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10316092693991400196422978373888242522466266942393788020785580565009324866806216007201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P01AtanP3 * (q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (10316092693991400196422978373888242522466266942393788020785580565009324866806216007201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10316092693991400196422978373888242522466266942393788020785580565009324866806216007201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10316092693991400196422978373888242522466266942393788020785580565009324866806216007201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P01AtanP3 * (q11EdgeS001G004082P01AtanDown ^ 2)) = q11EdgeS001G004082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01AtanDown ^ 2) 3 q11EdgeS001G004082P01AtanP3 q11EdgeS001G004082P01AtanP4 q11EdgeS001G004082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2526fc3a4e80e45b : q11EdgeS001G004082P01AtanP5 = N3.frac (18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanP5_exact : (q11EdgeS001G004082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P01AtanP5 = N3.frac (18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2526fc3a4e80e45b
  have hBridge2 : q11EdgeS001G004082P01AtanP4 = N3.frac (10316092693991400196422978373888242522466266942393788020785580565009324866806216007201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b860634454b4b9d6
  have hBridge3 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge10 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10316092693991400196422978373888242522466266942393788020785580565009324866806216007201 : Int) * (1792168373130961141801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P01AtanP4 * (q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P01AtanP4 * (q11EdgeS001G004082P01AtanDown ^ 2)) = q11EdgeS001G004082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01AtanDown ^ 2) 4 q11EdgeS001G004082P01AtanP4 q11EdgeS001G004082P01AtanP5 q11EdgeS001G004082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6cb69ac8e8ccf07b : q11EdgeS001G004082P01AtanP6 = N3.frac (33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanP6_exact : (q11EdgeS001G004082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P01AtanP6 = N3.frac (33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6cb69ac8e8ccf07b
  have hBridge2 : q11EdgeS001G004082P01AtanP5 = N3.frac (18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2526fc3a4e80e45b
  have hBridge3 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42334009651 : Int) * (42334009651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1792168373130961141801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P01AtanDown ^ 2) = (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanDown) := pow_two q11EdgeS001G004082P01AtanDown
  have hBridge10 : (q11EdgeS001G004082P01AtanDown ^ 2) = N3.frac (1792168373130961141801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18488175060458761844145317433943766209115320098244942515800135674424818028162833740681056746480286198109001 : Int) * (1792168373130961141801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P01AtanP5 * (q11EdgeS001G004082P01AtanDown ^ 2)) = N3.frac (33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P01AtanP5 * (q11EdgeS001G004082P01AtanDown ^ 2)) = q11EdgeS001G004082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P01AtanDown ^ 2) 5 q11EdgeS001G004082P01AtanP5 q11EdgeS001G004082P01AtanP6 q11EdgeS001G004082P01AtanP5_exact hBridge19
def q11EdgeS001G004082P01AtanSeries : QI := ⟨((5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Rat) / (45045 * 2 ^ 520)), ((5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082P01AtanShifted : QI := ⟨((5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Rat) / (45045 * 2 ^ 520)), ((5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082P01AtanPositive : QI := ⟨((4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G004082P01AtanValue : QI := ⟨((1684795717247 : Rat) / 1099511627776), ((1684795717249 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_766c6e90ded642ed : q11EdgeS001G004082P01AtanSeries.lo = N3.frac (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9122acb828595e3 : q11EdgeS001G004082P01AtanSeries.hi = N3.frac (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanSeries_exact : atser q11EdgeS001G004082P01AtanRatio = q11EdgeS001G004082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P01AtanRatio q11EdgeS001G004082P01AtanDown q11EdgeS001G004082P01AtanUp q11EdgeS001G004082P01AtanH0 q11EdgeS001G004082P01AtanP6 q11EdgeS001G004082P01AtanSeries
    q11EdgeS001G004082P01AtanDown_exact q11EdgeS001G004082P01AtanUp_exact q11EdgeS001G004082P01AtanH0_exact q11EdgeS001G004082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P01AtanDown = N3.frac (42334009651) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P01AtanUp = N3.frac (10583502413) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G004082P01AtanH0 = N3.frac (8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d0e1bec6dff37b5
  have hBridge7 : q11EdgeS001G004082P01AtanP6 = N3.frac (33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6cb69ac8e8ccf07b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42334009651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42334009651 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42334009651 : Int) * (8943078360187601157485565034876695358815376121600118288468976130811286873804290988430258310560213432942623821303855123121453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (378596365609831161571532681079658172915077040659014357186787237535853656975360473789418884659679030686812878180339902185729384547142903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanH0) = N3.frac (378596365609831161571532681079658172915077040659014357186787237535853656975360473789418884659679030686812878180339902185729384547142903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42334009651 : Int) * (33133922620262788363550844779143537638599448007017782438167817112855979087387041287005727462291567127129696467266989058015450801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1402691799981692090738731959509465485906750782052363517466014680413247974858497178216435927280926941335822914173981320375737493116649680451 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanP6) = N3.frac (1402691799981692090738731959509465485906750782052363517466014680413247974858497178216435927280926941335822914173981320375737493116649680451) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1402691799981692090738731959509465485906750782052363517466014680413247974858497178216435927280926941335822914173981320375737493116649680451 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1402691799981692090738731959509465485906750782052363517466014680413247974858497178216435927280926941335822914173981320375737493116649680451 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanP6) / (13 : Rat)) = N3.frac (1402691799981692090738731959509465485906750782052363517466014680413247974858497178216435927280926941335822914173981320375737493116649680451) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((378596365609831161571532681079658172915077040659014357186787237535853656975360473789418884659679030686812878180339902185729384547142903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1402691799981692090738731959509465485906750782052363517466014680413247974858497178216435927280926941335822914173981320375737493116649680451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanH0) - ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanP6) / (13 : Rat))) = N3.frac (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((378596365609831161571532681079658172915077040659014357186787237535853656975360473789418884659679030686812878180339902185729384547142903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1402691799981692090738731959509465485906750782052363517466014680413247974858497178216435927280926941335822914173981320375737493116649680451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5950033980773804266409817845771730839037094031446907544419424427921161742494638781116154395144917212814562606713971614432906826211073731362423379755790155458779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanH0) + ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanP6) / (13 : Rat))) = N3.frac (5950033980773804266409817845771730839037094031446907544419424427921161742494638781116154395144917212814562606713971614432906826211073731362423379755790155458779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10583502413 : Int) * 1099511627776 - (42334009651 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G004082P01AtanUp - q11EdgeS001G004082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5950033980773804266409817845771730839037094031446907544419424427921161742494638781116154395144917212814562606713971614432906826211073731362423379755790155458779 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanH0) + ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P01AtanUp - q11EdgeS001G004082P01AtanDown)) = N3.frac (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P01AtanSeries.lo = N3.frac (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_766c6e90ded642ed
  have hBridge52 : q11EdgeS001G004082P01AtanSeries.hi = N3.frac (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9122acb828595e3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanH0) - ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanP6) / (13 : Rat))) = q11EdgeS001G004082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanH0) + ((q11EdgeS001G004082P01AtanDown * q11EdgeS001G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P01AtanUp - q11EdgeS001G004082P01AtanDown)) = q11EdgeS001G004082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c51ef52e4a86c581 : q11EdgeS001G004082P01AtanShifted.lo = N3.frac (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a35fb0e1fd415639 : q11EdgeS001G004082P01AtanShifted.hi = N3.frac (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanShifted_exact : atanS q11EdgeS001G004082P01AtanReduced = q11EdgeS001G004082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P01AtanReduced q11EdgeS001G004082P01AtanRatio q11EdgeS001G004082P01AtanIndex q11EdgeS001G004082P01AtanSeries q11EdgeS001G004082P01AtanShifted
    q11EdgeS001G004082P01AtanIndex_exact q11EdgeS001G004082P01AtanRatio_exact q11EdgeS001G004082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P01AtanSeries.lo = N3.frac (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_766c6e90ded642ed
  have hBridge5 : q11EdgeS001G004082P01AtanSeries.hi = N3.frac (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9122acb828595e3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P01AtanSeries.lo) = N3.frac (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P01AtanSeries.hi) = N3.frac (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P01AtanShifted.lo = N3.frac (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c51ef52e4a86c581
  have hBridge17 : q11EdgeS001G004082P01AtanShifted.hi = N3.frac (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a35fb0e1fd415639
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P01AtanSeries.lo) = q11EdgeS001G004082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P01AtanSeries.hi) = q11EdgeS001G004082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ede0a35852235f45 : q11EdgeS001G004082P01AtanPositive.lo = N3.frac (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7599afba05e5cfb : q11EdgeS001G004082P01AtanPositive.hi = N3.frac (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P01AtanPositive_exact : atanP q11EdgeS001G004082P01AtanMagnitude = q11EdgeS001G004082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P01AtanMagnitude q11EdgeS001G004082P01AtanReduced q11EdgeS001G004082P01AtanShifted q11EdgeS001G004082P01AtanPositive
    q11EdgeS001G004082P01AtanReduced_exact q11EdgeS001G004082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P01AtanMagnitude = N3.frac (317310578631853466743) (12217268793750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12217268793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217268793749999999 rfl
  have hInt7 : (1 : Int) * 12217268793750000000 < (317310578631853466743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305093309838103466742 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P01AtanShifted.lo = N3.frac (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c51ef52e4a86c581
  have hBridge24 : q11EdgeS001G004082P01AtanShifted.hi = N3.frac (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a35fb0e1fd415639
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5950033980914423429858801715834314886253127207689353147755768053411612467740963651091290737503236401227057602554866018545270587539399185426896920567411996436699 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P01AtanShifted.hi) = N3.frac (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5950033980773804256689163671898604650217681552046311727085641508298282566455157045852345929375531767774661630657147910975654030985383181158562552457407869933349 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P01AtanShifted.lo) = N3.frac (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P01AtanPositive.lo = N3.frac (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ede0a35852235f45
  have hBridge46 : q11EdgeS001G004082P01AtanPositive.hi = N3.frac (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7599afba05e5cfb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P01AtanShifted.hi) = q11EdgeS001G004082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P01AtanShifted.lo) = q11EdgeS001G004082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P01AtanValue_exact : atanI q11EdgeS001G004082P01AtanArgument = q11EdgeS001G004082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P01AtanArgument q11EdgeS001G004082P01AtanMagnitude q11EdgeS001G004082P01AtanPositive q11EdgeS001G004082P01AtanValue
    q11EdgeS001G004082P01AtanMagnitude_exact q11EdgeS001G004082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P01AtanArgument = N3.frac (317310578631853466743) (12217268793750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12217268793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217268793749999999 rfl
  have hInt7 : (0 : Int) * 12217268793750000000 ≤ (317310578631853466743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317310578631853466743 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P01AtanPositive.lo = N3.frac (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ede0a35852235f45
  have hBridge10 : q11EdgeS001G004082P01AtanPositive.hi = N3.frac (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7599afba05e5cfb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684795717247 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75732419071981826811350995499306490554385909496520441872976914970618249932190952621795263169887143289157519323791050837656246974141039006547183225786742720112748749737951232 rfl
  have hInt13 : (4518786703905248963519564701146918595075211376482495976941711890341168395670372267718618872921950042600591255043418541807131471839135002733404074239636791997247494352923343057 : Int) * 1099511627776 < ((1684795717247 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2873265179581652383883531602372677585677586909783676626972520278547188687248780353872542763006519911888076294406727817134547579448047111595196487279482095679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P01AtanPositive.lo) = N3.frac (1684795717247) 1099511627776 := root129_rdn_cert (1684795717247 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684795717249 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75732639141160997290956811945448256850773331251136151915366791908013032115873374381551201014766277128338045677092184528086032051405763468696510127363581625878453218101428223 rfl
  have hInt17 : (4518786703907931061411233022192549403382169478887654874615316489871402119915467341829345740404480124838255434262315525118631970370869262193739610585759957453155191892461405999 : Int) * 1099511627776 ≤ (1684795717249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2873264959512473213403925785926535819381199488029060916930130401609793905065097932112786825161640778048895768053426683444117794370782387133047160377905256774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G004082P01AtanPositive.hi) = N3.frac (1684795717249) 1099511627776 := root129_rup_cert (1684795717249 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P01AtanValue.lo = N3.frac (1684795717247) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G004082P01AtanValue.hi = N3.frac (1684795717249) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684795717247 : Int) * 1099511627776 = (1684795717247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P01AtanPositive.lo) = q11EdgeS001G004082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684795717249 : Int) * 1099511627776 = (1684795717249 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P01AtanPositive.hi) = q11EdgeS001G004082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P01 : EV := ⟨⟨((-519660154799 : Rat) / 1099511627776), ((-129915038699 : Rat) / 274877906944)⟩, ⟨((778453426733 : Rat) / 1099511627776), ((389226713367 : Rat) / 549755813888)⟩, ⟨((1684795717247 : Rat) / 1099511627776), ((1684795717249 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G004082P01AtU_exact : edge q11EdgeS001G004082P01U q11EdgeS001G004082Y = q11EdgeS001G004082P01 := by
  refine q11Edge082_exact q11EdgeS001G004082P01U q11EdgeS001G004082Y q11EdgeS001G004082P01LogArgument q11EdgeS001G004082P01AtanArgument q11EdgeS001G004082P01LogValue q11EdgeS001G004082P01AtanValue q11EdgeS001G004082P01
    q11EdgeS001G004082P01LogArgument_exact q11EdgeS001G004082P01AtanArgument_exact q11EdgeS001G004082P01LogValue_exact q11EdgeS001G004082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P01U = N3.frac (317310578631853466743) (156432161782457222500) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (156432161782457222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156432161782457222499 rfl
  have hInt18 : (0 : Int) * 156432161782457222500 ≤ (317310578631853466743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317310578631853466743 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P01LogValue.lo = N3.frac (778453426733) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G004082P01LogValue.hi = N3.frac (389226713367) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (778453426733 : Int) * (1099511627776 : Int) = (778453426733 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.lo) = N3.frac (778453426733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (389226713367 : Int) * (549755813888 : Int) = (389226713367 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.hi) = N3.frac (389226713367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P01AtanValue.lo = N3.frac (1684795717247) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G004082P01AtanValue.hi = N3.frac (1684795717249) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((778453426733 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321058201043 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.lo) - (1 : Rat)) = N3.frac (-321058201043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317310578631853466743 : Int) * (-321058201043 : Int) * (171998980837948118312062812160000 : Int) = (-101875163547456270209290608412949 : Int) * 156432161782457222500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.lo) - (1 : Rat))) = N3.frac (-101875163547456270209290608412949) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (1684795717247 : Int) * (2149987260474351478900785152 : Int) = (257295026752067772010078125 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P01AtanValue.lo) = N3.frac (257295026752067772010078125) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101875163547456270209290608412949 : Int) * 2149987260474351478900785152 + (257295026752067772010078125 : Int) * 171998980837948118312062812160000) * (171998980837948118312062812160000 : Int) = (-81291561407290848448484358412949 : Int) * 171998980837948118312062812160000 * 2149987260474351478900785152 := rfl
  have hBridge57 : ((q11EdgeS001G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P01AtanValue.lo)) = N3.frac (-81291561407290848448484358412949) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((389226713367 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160529100521 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.hi) - (1 : Rat)) = N3.frac (-160529100521) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317310578631853466743 : Int) * (-160529100521 : Int) * (85999490418974059156031406080000 : Int) = (-50937581773569479815329377473103 : Int) * 156432161782457222500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.hi) - (1 : Rat))) = N3.frac (-50937581773569479815329377473103) (85999490418974059156031406080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (1684795717249 : Int) * (2149987260474351478900785152 : Int) = (257295026752373203729921875 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P01AtanValue.hi) = N3.frac (257295026752373203729921875) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50937581773569479815329377473103 : Int) * 2149987260474351478900785152 + (257295026752373203729921875 : Int) * 85999490418974059156031406080000) * (85999490418974059156031406080000 : Int) = (-40645780703474551666132502473103 : Int) * 85999490418974059156031406080000 * 2149987260474351478900785152 := rfl
  have hBridge77 : ((q11EdgeS001G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P01AtanValue.hi)) = N3.frac (-40645780703474551666132502473103) (85999490418974059156031406080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171998980837948118312062812160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-519660154799 : Int) * 171998980837948118312062812160000 ≤ (-81291561407290848448484358412949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135331803716166557380304569368576 rfl
  have hInt80 : (-81291561407290848448484358412949 : Int) * 1099511627776 < ((-519660154799 : Int)+1) * 171998980837948118312062812160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36667177121781560931758242791423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P01AtanValue.lo))) = N3.frac (-519660154799) 1099511627776 := root129_rdn_cert (-519660154799 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85999490418974059156031406080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-519660154796 : Int)-1) * 85999490418974059156031406080000 < (-40645780703474551666132502473103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83543285529554975024541778051071 rfl
  have hInt84 : (-40645780703474551666132502473103 : Int) * 1099511627776 ≤ (-519660154796 : Int) * 85999490418974059156031406080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2456204889419084131489628028928 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P01AtanValue.hi))) = N3.frac (-519660154796) 1099511627776 := root129_rup_cert (-519660154796 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P01.g.lo = N3.frac (-519660154799) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-519660154799 : Int) * 1099511627776 = (-519660154799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P01AtanValue.lo))) = q11EdgeS001G004082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P01.g.hi = N3.frac (-129915038699) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-519660154796 : Int) * 274877906944 = (-129915038699 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P01AtanValue.hi))) = q11EdgeS001G004082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P01.l.lo = N3.frac (778453426733) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778453426733 : Int) * 1099511627776 = (778453426733 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.lo) = q11EdgeS001G004082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P01.l.hi = N3.frac (389226713367) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (389226713367 : Int) * 549755813888 = (389226713367 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P01LogValue.hi) = q11EdgeS001G004082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P01.a.lo = N3.frac (1684795717247) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1684795717247 : Int) * 1099511627776 = (1684795717247 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G004082P01AtanValue.lo = q11EdgeS001G004082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P01.a.hi = N3.frac (1684795717249) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1684795717249 : Int) * 1099511627776 = (1684795717249 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G004082P01AtanValue.hi = q11EdgeS001G004082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P01_exact : edge (q11EdgeS001G004082X - pinnedEdge 1) q11EdgeS001G004082Y = q11EdgeS001G004082P01 := by
  rw [q11EdgeS001G004082P01U_exact]
  exact q11EdgeS001G004082P01AtU_exact

end Li2Lean.P0.Q11Data
end
