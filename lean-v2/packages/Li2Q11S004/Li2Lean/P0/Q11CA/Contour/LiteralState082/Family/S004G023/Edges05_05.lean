/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G023.Coordinates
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
def q11EdgeS004G023082P05U : Rat := ((212271734131059064813 : Rat) / 182595606583048122500)
def q11EdgeS004G023082P05LogArgument : Rat := ((66646632155094941406075832453658134724969 : Rat) / 33341155543431286850044583150775006250000)
def q11EdgeS004G023082P05AtanArgument : Rat := ((16328594933158389601 : Rat) / 11302024493750000000)
theorem q11EdgeS004G023082P05U_exact : q11EdgeS004G023082X - pinnedEdge 5 = q11EdgeS004G023082P05U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (28 : Int) * 365191213166096245000) * (182595606583048122500 : Int) = (212271734131059064813 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 5) = N3.frac (212271734131059064813) (182595606583048122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P05U = N3.frac (212271734131059064813) (182595606583048122500) := rfl
  have hInt9 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (212271734131059064813 : Int) * 182595606583048122500 = (212271734131059064813 : Int) * 182595606583048122500 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 5) = q11EdgeS004G023082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P05LogArgument_exact : q11EdgeS004G023082P05U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P05LogArgument := by
  have hBridge1 : q11EdgeS004G023082P05U = N3.frac (212271734131059064813) (182595606583048122500) := rfl
  have hInt2 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212271734131059064813 : Int) * (212271734131059064813 : Int) * (33341155543431286850044583150775006250000 : Int) = (45059289111007025905724269953658134724969 : Int) * 182595606583048122500 * 182595606583048122500 := rfl
  have hBridge6 : (q11EdgeS004G023082P05U * q11EdgeS004G023082P05U) = N3.frac (45059289111007025905724269953658134724969) (33341155543431286850044583150775006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05U ^ 2) = (q11EdgeS004G023082P05U * q11EdgeS004G023082P05U) := pow_two q11EdgeS004G023082P05U
  have hBridge8 : (q11EdgeS004G023082P05U ^ 2) = N3.frac (45059289111007025905724269953658134724969) (33341155543431286850044583150775006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt10 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770527367500000 : Int) * (58770527367500000 : Int) * (5334584886949005896007133304124001 : Int) = (3453974887054066480056250000000000 : Int) * 73038242633219249 * 73038242633219249 := rfl
  have hBridge14 : (q11EdgeS004G023082Y * q11EdgeS004G023082Y) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G023082Y ^ 2) = (q11EdgeS004G023082Y * q11EdgeS004G023082Y) := pow_two q11EdgeS004G023082Y
  have hBridge16 : (q11EdgeS004G023082Y ^ 2) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := hBridge15.trans hBridge14
  have hInt17 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((45059289111007025905724269953658134724969 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 33341155543431286850044583150775006250000) * (33341155543431286850044583150775006250000 : Int) = (66646632155094941406075832453658134724969 : Int) * 33341155543431286850044583150775006250000 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P05U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (66646632155094941406075832453658134724969) (33341155543431286850044583150775006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P05LogArgument = N3.frac (66646632155094941406075832453658134724969) (33341155543431286850044583150775006250000) := rfl
  have hInt23 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66646632155094941406075832453658134724969 : Int) * 33341155543431286850044583150775006250000 = (66646632155094941406075832453658134724969 : Int) * 33341155543431286850044583150775006250000 := rfl
  have hBridge26 : ((q11EdgeS004G023082P05U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P05AtanArgument_exact : q11EdgeS004G023082P05U / q11EdgeS004G023082Y = q11EdgeS004G023082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P05U = N3.frac (212271734131059064813) (182595606583048122500) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11302024493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (212271734131059064813 : Int) * 73038242633219249 * (11302024493750000000 : Int) = (16328594933158389601 : Int) * 182595606583048122500 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P05U / q11EdgeS004G023082Y) = N3.frac (16328594933158389601) (11302024493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P05AtanArgument = N3.frac (16328594933158389601) (11302024493750000000) := rfl
  have hInt10 : (11302024493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11302024493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16328594933158389601 : Int) * 11302024493750000000 = (16328594933158389601 : Int) * 11302024493750000000 := rfl
  have hBridge13 : (q11EdgeS004G023082P05U / q11EdgeS004G023082Y) = q11EdgeS004G023082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P05LogK : Int := 1
def q11EdgeS004G023082P05LogDown : Rat := ((1098923324825 : Rat) / 1099511627776)
def q11EdgeS004G023082P05LogUp : Rat := ((549461662413 : Rat) / 549755813888)
def q11EdgeS004G023082P05LogY : Rat := ((-588302951 : Rat) / 2198434952601)
theorem q11EdgeS004G023082P05LogK_exact : logRed q11EdgeS004G023082P05LogArgument = q11EdgeS004G023082P05LogK := by
  have hBridge1 : q11EdgeS004G023082P05LogArgument = N3.frac (66646632155094941406075832453658134724969) (33341155543431286850044583150775006250000) := rfl
  have hInt2 : (33341155543431286850044583150775006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12970773472774504051327209006251949541129 : Int) * 66646632155094941406075832453658134724969 + (-25927666702523066794524538542996773932027 : Int) * 33341155543431286850044583150775006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P05LogArgument.num = (66646632155094941406075832453658134724969 : Int) ∧ q11EdgeS004G023082P05LogArgument.den = (33341155543431286850044583150775006250000 : Nat) := N3.canonical hInt2 (12970773472774504051327209006251949541129) (-25927666702523066794524538542996773932027) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 66646632155094941406075832453658134724969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (66646632155094941406075832453658134724969 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 66646632155094941406075832453658134724969 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 33341155543431286850044583150775006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33341155543431286850044583150775006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33341155543431286850044583150775006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66682311086862573700089166301550012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66646632155094941406075832453658134724969 : Int) * 1 * (66682311086862573700089166301550012500000 : Int) = (66646632155094941406075832453658134724969 : Int) * 33341155543431286850044583150775006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P05LogArgument / pow2z (1 : Int)) = N3.frac (66646632155094941406075832453658134724969) (66682311086862573700089166301550012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (66682311086862573700089166301550012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66682311086862573700089166301550012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (66646632155094941406075832453658134724969 : Int) * 3 ≤ (4 : Int) * 66682311086862573700089166301550012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66789347882165470582129167845225645825093 rfl
  have hBridge42 : (q11EdgeS004G023082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (66682311086862573700089166301550012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66682311086862573700089166301550012499999 rfl
  have hInt45 : (2 : Int) * 66682311086862573700089166301550012500000 ≤ (66646632155094941406075832453658134724969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66575274291559676818049164757874379174907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G023082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 66646632155094941406075832453658134724969 : Int) - (Nat.log2 33341155543431286850044583150775006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G023082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G023082P05LogDown_exact : rdn (q11EdgeS004G023082P05LogArgument / pow2z q11EdgeS004G023082P05LogK) = q11EdgeS004G023082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogArgument = N3.frac (66646632155094941406075832453658134724969) (33341155543431286850044583150775006250000) := rfl
  have hInt10 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66682311086862573700089166301550012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66646632155094941406075832453658134724969 : Int) * 1 * (66682311086862573700089166301550012500000 : Int) = (66646632155094941406075832453658134724969 : Int) * 33341155543431286850044583150775006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P05LogArgument / pow2z q11EdgeS004G023082P05LogK) = N3.frac (66646632155094941406075832453658134724969) (66682311086862573700089166301550012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66682311086862573700089166301550012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1098923324825 : Int) * 66682311086862573700089166301550012500000 ≤ (66646632155094941406075832453658134724969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46763048859191726554215509754264948638944 rfl
  have hInt18 : (66646632155094941406075832453658134724969 : Int) * 1099511627776 < ((1098923324825 : Int)+1) * 66682311086862573700089166301550012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19919262227670847145873656547285063861055 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P05LogArgument / pow2z q11EdgeS004G023082P05LogK)) = N3.frac (1098923324825) 1099511627776 := root129_rdn_cert (1098923324825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P05LogDown = N3.frac (1098923324825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1098923324825 : Int) * 1099511627776 = (1098923324825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P05LogArgument / pow2z q11EdgeS004G023082P05LogK)) = q11EdgeS004G023082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P05LogUp_exact : rup (q11EdgeS004G023082P05LogArgument / pow2z q11EdgeS004G023082P05LogK) = q11EdgeS004G023082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogArgument = N3.frac (66646632155094941406075832453658134724969) (33341155543431286850044583150775006250000) := rfl
  have hInt10 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (66682311086862573700089166301550012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66646632155094941406075832453658134724969 : Int) * 1 * (66682311086862573700089166301550012500000 : Int) = (66646632155094941406075832453658134724969 : Int) * 33341155543431286850044583150775006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P05LogArgument / pow2z q11EdgeS004G023082P05LogK) = N3.frac (66646632155094941406075832453658134724969) (66682311086862573700089166301550012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (66682311086862573700089166301550012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1098923324826 : Int)-1) * 66682311086862573700089166301550012500000 < (66646632155094941406075832453658134724969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46763048859191726554215509754264948638943 rfl
  have hInt18 : (66646632155094941406075832453658134724969 : Int) * 1099511627776 ≤ (1098923324826 : Int) * 66682311086862573700089166301550012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19919262227670847145873656547285063861056 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P05LogArgument / pow2z q11EdgeS004G023082P05LogK)) = N3.frac (1098923324826) 1099511627776 := root129_rup_cert (1098923324826 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P05LogUp = N3.frac (549461662413) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1098923324826 : Int) * 549755813888 = (549461662413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P05LogArgument / pow2z q11EdgeS004G023082P05LogK)) = q11EdgeS004G023082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P05LogY_exact : logCoordinate q11EdgeS004G023082P05LogDown = q11EdgeS004G023082P05LogY := by
  have hBridge1 : q11EdgeS004G023082P05LogDown = N3.frac (1098923324825) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1098923324825 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-588302951 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P05LogDown - (1 : Rat)) = N3.frac (-588302951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1098923324825 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2198434952601 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P05LogDown + (1 : Rat)) = N3.frac (2198434952601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-588302951 : Int) * 1099511627776 * (2198434952601 : Int) = (-588302951 : Int) * 1099511627776 * (2198434952601 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P05LogDown - (1 : Rat)) / (q11EdgeS004G023082P05LogDown + (1 : Rat))) = N3.frac (-588302951) (2198434952601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P05LogDown = ((q11EdgeS004G023082P05LogDown - (1 : Rat)) / (q11EdgeS004G023082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P05LogDown = N3.frac (-588302951) (2198434952601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt23 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-588302951 : Int) * 2198434952601 = (-588302951 : Int) * 2198434952601 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P05LogDown = q11EdgeS004G023082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P05LogH0 : Rat := ((1015305975212960338890971542324461447364652524348808553895160026483653006439341836895061172498549153837185830041547722213998412 : Rat) / 1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385)
def q11EdgeS004G023082P05LogH1 : Rat := ((70024248263580318971072057208833034546498179493158545321136494601644030954318138966960116862494081227 : Rat) / 210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385)
def q11EdgeS004G023082P05LogH2 : Rat := ((8693055827452503364727817885499157958438016118165222803087102296955203969632 : Rat) / 43465276914007645132693609688579060898313888462700226890566062263684979506385)
def q11EdgeS004G023082P05LogH3 : Rat := ((256949152881069385062628856168676515793730662237271 : Rat) / 1798643969988743313394340569561065729013216576520877)
def q11EdgeS004G023082P05LogH4 : Rat := ((5907142418210959075676980 : Rat) / 53164278648995372283317211)
def q11EdgeS004G023082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P05LogP1 : Rat := ((346100362155308401 : Rat) / 4833116240817761116665201)
def q11EdgeS004G023082P05LogP2 : Rat := ((119785460684035631639603023421176801 : Rat) / 23359012597256406667458968435857996480691124370401)
def q11EdgeS004G023082P05LogP3 : Rat := ((41457791323685188093251200119335523134410480501605201 : Rat) / 112896823153266610734269116074231327008607502500520069845626135749831115601)
def q11EdgeS004G023082P05LogP4 : Rat := ((14348556591286646052585550108383550538143851238703301451528743700593601 : Rat) / 545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801)
def q11EdgeS004G023082P05LogP5 : Rat := ((4966040632650245625416469459560709779135307650571172086834102710038573110661576922142001 : Rat) / 2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001)
def q11EdgeS004G023082P05LogP6 : Rat := ((1718748461438226860303494521056582846365378023066619959870853855391568831729295270382637925420737670250401 : Rat) / 12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201)
theorem q11EdgeS004G023082P05LogH6_exact : hsum (q11EdgeS004G023082P05LogY ^ 2) 6 0 = q11EdgeS004G023082P05LogH6 := by
  have hBridge1 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt2 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge6 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge8 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P05LogH5_exact : hsum (q11EdgeS004G023082P05LogY ^ 2) 5 1 = q11EdgeS004G023082P05LogH5 := by
  have hBridge1 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt2 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge6 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge8 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (346100362155308401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4833116240817761116665201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH6)) = q11EdgeS004G023082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 5 0 q11EdgeS004G023082P05LogH6 q11EdgeS004G023082P05LogH5 q11EdgeS004G023082P05LogH6_exact hBridge32
theorem q11EdgeS004G023082P05LogH4_exact : hsum (q11EdgeS004G023082P05LogY ^ 2) 4 2 = q11EdgeS004G023082P05LogH4 := by
  have hBridge1 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt2 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge6 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge8 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogH4 = N3.frac (5907142418210959075676980) (53164278648995372283317211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53164278648995372283317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (346100362155308401 : Int) * (1 : Int) * (53164278648995372283317211 : Int) = (346100362155308401 : Int) * 4833116240817761116665201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH5) = N3.frac (346100362155308401) (53164278648995372283317211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53164278648995372283317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53164278648995372283317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53164278648995372283317211 + (346100362155308401 : Int) * 9) * (53164278648995372283317211 : Int) = (5907142418210959075676980 : Int) * 9 * 53164278648995372283317211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH5)) = N3.frac (5907142418210959075676980) (53164278648995372283317211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53164278648995372283317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53164278648995372283317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5907142418210959075676980 : Int) * 53164278648995372283317211 = (5907142418210959075676980 : Int) * 53164278648995372283317211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH5)) = q11EdgeS004G023082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 4 1 q11EdgeS004G023082P05LogH5 q11EdgeS004G023082P05LogH4 q11EdgeS004G023082P05LogH5_exact hBridge32
theorem q11EdgeS004G023082P05LogH3_exact : hsum (q11EdgeS004G023082P05LogY ^ 2) 3 3 = q11EdgeS004G023082P05LogH3 := by
  have hBridge1 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt2 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge6 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge8 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogH3 = N3.frac (256949152881069385062628856168676515793730662237271) (1798643969988743313394340569561065729013216576520877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P05LogH4 = N3.frac (5907142418210959075676980) (53164278648995372283317211) := rfl
  have hInt19 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53164278648995372283317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256949138569820473342048652794437961287602368074411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (346100362155308401 : Int) * (5907142418210959075676980 : Int) * (256949138569820473342048652794437961287602368074411 : Int) = (2044464130245797171910605507786589756308980 : Int) * 4833116240817761116665201 * 53164278648995372283317211 := rfl
  have hBridge23 : ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH4) = N3.frac (2044464130245797171910605507786589756308980) (256949138569820473342048652794437961287602368074411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256949138569820473342048652794437961287602368074411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1798643969988743313394340569561065729013216576520877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256949138569820473342048652794437961287602368074411 + (2044464130245797171910605507786589756308980 : Int) * 7) * (1798643969988743313394340569561065729013216576520877 : Int) = (256949152881069385062628856168676515793730662237271 : Int) * 7 * 256949138569820473342048652794437961287602368074411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH4)) = N3.frac (256949152881069385062628856168676515793730662237271) (1798643969988743313394340569561065729013216576520877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1798643969988743313394340569561065729013216576520877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1798643969988743313394340569561065729013216576520877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (256949152881069385062628856168676515793730662237271 : Int) * 1798643969988743313394340569561065729013216576520877 = (256949152881069385062628856168676515793730662237271 : Int) * 1798643969988743313394340569561065729013216576520877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH4)) = q11EdgeS004G023082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 3 2 q11EdgeS004G023082P05LogH4 q11EdgeS004G023082P05LogH3 q11EdgeS004G023082P05LogH4_exact hBridge32
theorem q11EdgeS004G023082P05LogH2_exact : hsum (q11EdgeS004G023082P05LogY ^ 2) 2 4 = q11EdgeS004G023082P05LogH2 := by
  have hBridge1 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt2 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge6 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge8 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogH2 = N3.frac (8693055827452503364727817885499157958438016118165222803087102296955203969632) (43465276914007645132693609688579060898313888462700226890566062263684979506385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P05LogH3 = N3.frac (256949152881069385062628856168676515793730662237271) (1798643969988743313394340569561065729013216576520877) := rfl
  have hInt19 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1798643969988743313394340569561065729013216576520877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8693055382801529026538721937715812179662777692540045378113212452736995901277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (346100362155308401 : Int) * (256949152881069385062628856168676515793730662237271 : Int) * (8693055382801529026538721937715812179662777692540045378113212452736995901277 : Int) = (88930194867637819189556669155755047685125035484994777968843641613671 : Int) * 4833116240817761116665201 * 1798643969988743313394340569561065729013216576520877 := rfl
  have hBridge23 : ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH3) = N3.frac (88930194867637819189556669155755047685125035484994777968843641613671) (8693055382801529026538721937715812179662777692540045378113212452736995901277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8693055382801529026538721937715812179662777692540045378113212452736995901277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43465276914007645132693609688579060898313888462700226890566062263684979506385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8693055382801529026538721937715812179662777692540045378113212452736995901277 + (88930194867637819189556669155755047685125035484994777968843641613671 : Int) * 5) * (43465276914007645132693609688579060898313888462700226890566062263684979506385 : Int) = (8693055827452503364727817885499157958438016118165222803087102296955203969632 : Int) * 5 * 8693055382801529026538721937715812179662777692540045378113212452736995901277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH3)) = N3.frac (8693055827452503364727817885499157958438016118165222803087102296955203969632) (43465276914007645132693609688579060898313888462700226890566062263684979506385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43465276914007645132693609688579060898313888462700226890566062263684979506385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43465276914007645132693609688579060898313888462700226890566062263684979506385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8693055827452503364727817885499157958438016118165222803087102296955203969632 : Int) * 43465276914007645132693609688579060898313888462700226890566062263684979506385 = (8693055827452503364727817885499157958438016118165222803087102296955203969632 : Int) * 43465276914007645132693609688579060898313888462700226890566062263684979506385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH3)) = q11EdgeS004G023082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 2 3 q11EdgeS004G023082P05LogH3 q11EdgeS004G023082P05LogH2 q11EdgeS004G023082P05LogH3_exact hBridge32
theorem q11EdgeS004G023082P05LogH1_exact : hsum (q11EdgeS004G023082P05LogY ^ 2) 1 5 = q11EdgeS004G023082P05LogH1 := by
  have hBridge1 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt2 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge6 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge8 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogH1 = N3.frac (70024248263580318971072057208833034546498179493158545321136494601644030954318138966960116862494081227) (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P05LogH2 = N3.frac (8693055827452503364727817885499157958438016118165222803087102296955203969632) (43465276914007645132693609688579060898313888462700226890566062263684979506385) := rfl
  have hInt19 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43465276914007645132693609688579060898313888462700226890566062263684979506385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (346100362155308401 : Int) * (8693055827452503364727817885499157958438016118165222803087102296955203969632 : Int) * (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 : Int) = (3008669770117625552703896002664330316126653642430251128883568629863423313137012103936398478432 : Int) * 4833116240817761116665201 * 43465276914007645132693609688579060898313888462700226890566062263684979506385 := rfl
  have hBridge23 : ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH2) = N3.frac (3008669770117625552703896002664330316126653642430251128883568629863423313137012103936398478432) (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 + (3008669770117625552703896002664330316126653642430251128883568629863423313137012103936398478432 : Int) * 3) * (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 : Int) = (70024248263580318971072057208833034546498179493158545321136494601644030954318138966960116862494081227 : Int) * 3 * 210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH2)) = N3.frac (70024248263580318971072057208833034546498179493158545321136494601644030954318138966960116862494081227) (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70024248263580318971072057208833034546498179493158545321136494601644030954318138966960116862494081227 : Int) * 210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 = (70024248263580318971072057208833034546498179493158545321136494601644030954318138966960116862494081227 : Int) * 210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH2)) = q11EdgeS004G023082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 1 4 q11EdgeS004G023082P05LogH2 q11EdgeS004G023082P05LogH1 q11EdgeS004G023082P05LogH2_exact hBridge32
theorem q11EdgeS004G023082P05LogH0_exact : hsum (q11EdgeS004G023082P05LogY ^ 2) 0 6 = q11EdgeS004G023082P05LogH0 := by
  have hBridge1 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt2 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge6 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge8 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P05LogH0 = N3.frac (1015305975212960338890971542324461447364652524348808553895160026483653006439341836895061172498549153837185830041547722213998412) (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P05LogH1 = N3.frac (70024248263580318971072057208833034546498179493158545321136494601644030954318138966960116862494081227) (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385) := rfl
  have hInt19 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (346100362155308401 : Int) * (70024248263580318971072057208833034546498179493158545321136494601644030954318138966960116862494081227 : Int) * (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 : Int) = (24235417683678373841007192402528989314985907426317541465532191146351785387755179778340856693925873316209196801329488027 : Int) * 4833116240817761116665201 * 210072735764731646560339513514811095646503590099514708672656097154226203272684477489844038778286808385 := rfl
  have hBridge23 : ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH1) = N3.frac (24235417683678373841007192402528989314985907426317541465532191146351785387755179778340856693925873316209196801329488027) (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 + (24235417683678373841007192402528989314985907426317541465532191146351785387755179778340856693925873316209196801329488027 : Int) * 1) * (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 : Int) = (1015305975212960338890971542324461447364652524348808553895160026483653006439341836895061172498549153837185830041547722213998412 : Int) * 1 * 1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH1)) = N3.frac (1015305975212960338890971542324461447364652524348808553895160026483653006439341836895061172498549153837185830041547722213998412) (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1015305975212960338890971542324461447364652524348808553895160026483653006439341836895061172498549153837185830041547722213998412 : Int) * 1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 = (1015305975212960338890971542324461447364652524348808553895160026483653006439341836895061172498549153837185830041547722213998412 : Int) * 1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P05LogY ^ 2) * q11EdgeS004G023082P05LogH1)) = q11EdgeS004G023082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 0 5 q11EdgeS004G023082P05LogH1 q11EdgeS004G023082P05LogH0 q11EdgeS004G023082P05LogH1_exact hBridge32
theorem q11EdgeS004G023082P05LogP0_exact : (q11EdgeS004G023082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P05LogP0 := by
  have hBridge1 : q11EdgeS004G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P05LogP1_exact : (q11EdgeS004G023082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P05LogP1 := by
  have hBridge1 : q11EdgeS004G023082P05LogP1 = N3.frac (346100362155308401) (4833116240817761116665201) := rfl
  have hBridge2 : q11EdgeS004G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt4 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge8 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge10 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (346100362155308401 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 1 * 4833116240817761116665201 := rfl
  have hBridge15 : (q11EdgeS004G023082P05LogP0 * (q11EdgeS004G023082P05LogY ^ 2)) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346100362155308401 : Int) * 4833116240817761116665201 = (346100362155308401 : Int) * 4833116240817761116665201 := rfl
  have hBridge19 : (q11EdgeS004G023082P05LogP0 * (q11EdgeS004G023082P05LogY ^ 2)) = q11EdgeS004G023082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 0 q11EdgeS004G023082P05LogP0 q11EdgeS004G023082P05LogP1 q11EdgeS004G023082P05LogP0_exact hBridge19
theorem q11EdgeS004G023082P05LogP2_exact : (q11EdgeS004G023082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P05LogP2 := by
  have hBridge1 : q11EdgeS004G023082P05LogP2 = N3.frac (119785460684035631639603023421176801) (23359012597256406667458968435857996480691124370401) := rfl
  have hBridge2 : q11EdgeS004G023082P05LogP1 = N3.frac (346100362155308401) (4833116240817761116665201) := rfl
  have hBridge3 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt4 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge8 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge10 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge9.trans hBridge8
  have hInt11 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23359012597256406667458968435857996480691124370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346100362155308401 : Int) * (346100362155308401 : Int) * (23359012597256406667458968435857996480691124370401 : Int) = (119785460684035631639603023421176801 : Int) * 4833116240817761116665201 * 4833116240817761116665201 := rfl
  have hBridge15 : (q11EdgeS004G023082P05LogP1 * (q11EdgeS004G023082P05LogY ^ 2)) = N3.frac (119785460684035631639603023421176801) (23359012597256406667458968435857996480691124370401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23359012597256406667458968435857996480691124370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23359012597256406667458968435857996480691124370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119785460684035631639603023421176801 : Int) * 23359012597256406667458968435857996480691124370401 = (119785460684035631639603023421176801 : Int) * 23359012597256406667458968435857996480691124370401 := rfl
  have hBridge19 : (q11EdgeS004G023082P05LogP1 * (q11EdgeS004G023082P05LogY ^ 2)) = q11EdgeS004G023082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 1 q11EdgeS004G023082P05LogP1 q11EdgeS004G023082P05LogP2 q11EdgeS004G023082P05LogP1_exact hBridge19
theorem q11EdgeS004G023082P05LogP3_exact : (q11EdgeS004G023082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P05LogP3 := by
  have hBridge1 : q11EdgeS004G023082P05LogP3 = N3.frac (41457791323685188093251200119335523134410480501605201) (112896823153266610734269116074231327008607502500520069845626135749831115601) := rfl
  have hBridge2 : q11EdgeS004G023082P05LogP2 = N3.frac (119785460684035631639603023421176801) (23359012597256406667458968435857996480691124370401) := rfl
  have hBridge3 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt4 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge8 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge10 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge9.trans hBridge8
  have hInt11 : (23359012597256406667458968435857996480691124370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112896823153266610734269116074231327008607502500520069845626135749831115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119785460684035631639603023421176801 : Int) * (346100362155308401 : Int) * (112896823153266610734269116074231327008607502500520069845626135749831115601 : Int) = (41457791323685188093251200119335523134410480501605201 : Int) * 23359012597256406667458968435857996480691124370401 * 4833116240817761116665201 := rfl
  have hBridge15 : (q11EdgeS004G023082P05LogP2 * (q11EdgeS004G023082P05LogY ^ 2)) = N3.frac (41457791323685188093251200119335523134410480501605201) (112896823153266610734269116074231327008607502500520069845626135749831115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (112896823153266610734269116074231327008607502500520069845626135749831115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (112896823153266610734269116074231327008607502500520069845626135749831115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41457791323685188093251200119335523134410480501605201 : Int) * 112896823153266610734269116074231327008607502500520069845626135749831115601 = (41457791323685188093251200119335523134410480501605201 : Int) * 112896823153266610734269116074231327008607502500520069845626135749831115601 := rfl
  have hBridge19 : (q11EdgeS004G023082P05LogP2 * (q11EdgeS004G023082P05LogY ^ 2)) = q11EdgeS004G023082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 2 q11EdgeS004G023082P05LogP2 q11EdgeS004G023082P05LogP3 q11EdgeS004G023082P05LogP2_exact hBridge19
theorem q11EdgeS004G023082P05LogP4_exact : (q11EdgeS004G023082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P05LogP4 := by
  have hBridge1 : q11EdgeS004G023082P05LogP4 = N3.frac (14348556591286646052585550108383550538143851238703301451528743700593601) (545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801) := rfl
  have hBridge2 : q11EdgeS004G023082P05LogP3 = N3.frac (41457791323685188093251200119335523134410480501605201) (112896823153266610734269116074231327008607502500520069845626135749831115601) := rfl
  have hBridge3 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt4 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge8 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge10 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge9.trans hBridge8
  have hInt11 : (112896823153266610734269116074231327008607502500520069845626135749831115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41457791323685188093251200119335523134410480501605201 : Int) * (346100362155308401 : Int) * (545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801 : Int) = (14348556591286646052585550108383550538143851238703301451528743700593601 : Int) * 112896823153266610734269116074231327008607502500520069845626135749831115601 * 4833116240817761116665201 := rfl
  have hBridge15 : (q11EdgeS004G023082P05LogP3 * (q11EdgeS004G023082P05LogY ^ 2)) = N3.frac (14348556591286646052585550108383550538143851238703301451528743700593601) (545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14348556591286646052585550108383550538143851238703301451528743700593601 : Int) * 545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801 = (14348556591286646052585550108383550538143851238703301451528743700593601 : Int) * 545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801 := rfl
  have hBridge19 : (q11EdgeS004G023082P05LogP3 * (q11EdgeS004G023082P05LogY ^ 2)) = q11EdgeS004G023082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 3 q11EdgeS004G023082P05LogP3 q11EdgeS004G023082P05LogP4 q11EdgeS004G023082P05LogP3_exact hBridge19
theorem q11EdgeS004G023082P05LogP5_exact : (q11EdgeS004G023082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P05LogP5 := by
  have hBridge1 : q11EdgeS004G023082P05LogP5 = N3.frac (4966040632650245625416469459560709779135307650571172086834102710038573110661576922142001) (2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001) := rfl
  have hBridge2 : q11EdgeS004G023082P05LogP4 = N3.frac (14348556591286646052585550108383550538143851238703301451528743700593601) (545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801) := rfl
  have hBridge3 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt4 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge8 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge10 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge9.trans hBridge8
  have hInt11 : (545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14348556591286646052585550108383550538143851238703301451528743700593601 : Int) * (346100362155308401 : Int) * (2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001 : Int) = (4966040632650245625416469459560709779135307650571172086834102710038573110661576922142001 : Int) * 545643469518783497559323411726782066614295039219518723825080771829158969539440201272322178644900801 * 4833116240817761116665201 := rfl
  have hBridge15 : (q11EdgeS004G023082P05LogP4 * (q11EdgeS004G023082P05LogY ^ 2)) = N3.frac (4966040632650245625416469459560709779135307650571172086834102710038573110661576922142001) (2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4966040632650245625416469459560709779135307650571172086834102710038573110661576922142001 : Int) * 2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001 = (4966040632650245625416469459560709779135307650571172086834102710038573110661576922142001 : Int) * 2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001 := rfl
  have hBridge19 : (q11EdgeS004G023082P05LogP4 * (q11EdgeS004G023082P05LogY ^ 2)) = q11EdgeS004G023082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 4 q11EdgeS004G023082P05LogP4 q11EdgeS004G023082P05LogP5 q11EdgeS004G023082P05LogP4_exact hBridge19
theorem q11EdgeS004G023082P05LogP6_exact : (q11EdgeS004G023082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P05LogP6 := by
  have hBridge1 : q11EdgeS004G023082P05LogP6 = N3.frac (1718748461438226860303494521056582846365378023066619959870853855391568831729295270382637925420737670250401) (12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201) := rfl
  have hBridge2 : q11EdgeS004G023082P05LogP5 = N3.frac (4966040632650245625416469459560709779135307650571172086834102710038573110661576922142001) (2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001) := rfl
  have hBridge3 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hInt4 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge8 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge10 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge9.trans hBridge8
  have hInt11 : (2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4966040632650245625416469459560709779135307650571172086834102710038573110661576922142001 : Int) * (346100362155308401 : Int) * (12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201 : Int) = (1718748461438226860303494521056582846365378023066619959870853855391568831729295270382637925420737670250401 : Int) * 2637158314227383520032721302122776739832891452890652279422385872601199636591055712051639984825175220548863672291820573726001 * 4833116240817761116665201 := rfl
  have hBridge15 : (q11EdgeS004G023082P05LogP5 * (q11EdgeS004G023082P05LogY ^ 2)) = N3.frac (1718748461438226860303494521056582846365378023066619959870853855391568831729295270382637925420737670250401) (12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1718748461438226860303494521056582846365378023066619959870853855391568831729295270382637925420737670250401 : Int) * 12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201 = (1718748461438226860303494521056582846365378023066619959870853855391568831729295270382637925420737670250401 : Int) * 12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201 := rfl
  have hBridge19 : (q11EdgeS004G023082P05LogP5 * (q11EdgeS004G023082P05LogY ^ 2)) = q11EdgeS004G023082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05LogY ^ 2) 5 q11EdgeS004G023082P05LogP5 q11EdgeS004G023082P05LogP6 q11EdgeS004G023082P05LogP5_exact hBridge19
def q11EdgeS004G023082P05LogPositive : QI := ⟨((380767462195 : Rat) / 549755813888), ((95191865549 : Rat) / 137438953472)⟩
theorem q11EdgeS004G023082P05LogPositive_exact : logPos q11EdgeS004G023082P05LogArgument q11EdgeS004G023082P05LogK = q11EdgeS004G023082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P05LogArgument q11EdgeS004G023082P05LogK q11EdgeS004G023082P05LogDown q11EdgeS004G023082P05LogUp q11EdgeS004G023082P05LogY q11EdgeS004G023082P05LogH0 q11EdgeS004G023082P05LogP6 q11EdgeS004G023082P05LogPositive
    q11EdgeS004G023082P05LogDown_exact q11EdgeS004G023082P05LogUp_exact q11EdgeS004G023082P05LogY_exact q11EdgeS004G023082P05LogH0_exact q11EdgeS004G023082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P05LogDown = N3.frac (1098923324825) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P05LogUp = N3.frac (549461662413) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082P05LogY = N3.frac (-588302951) (2198434952601) := rfl
  have hBridge7 : q11EdgeS004G023082P05LogH0 = N3.frac (1015305975212960338890971542324461447364652524348808553895160026483653006439341836895061172498549153837185830041547722213998412) (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385) := rfl
  have hBridge8 : q11EdgeS004G023082P05LogP6 = N3.frac (1718748461438226860303494521056582846365378023066619959870853855391568831729295270382637925420737670250401) (12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1098923324825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1098923324824 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2198434952601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2198434952600 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-588302951 : Int) * 1 < (0 : Int) * 2198434952601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588302950 rfl
  have hBridge16 : q11EdgeS004G023082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G023082P05LogY) = N3.frac (588302951) (2198434952601) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-588302951) (2198434952601))
  have hInt18 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-588302951 : Int) * (1015305975212960338890971542324461447364652524348808553895160026483653006439341836895061172498549153837185830041547722213998412 : Int) * (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 : Int) = (-597307501385717420815518625606502068970356253164003425590565188197571216948286805143125165106416510420969397348826977585823519288913812 : Int) * 2198434952601 * 1015305950977542655212597701317269044835663209362901127577618560951461860087556449139881394157692459911312513832350920884510385 := rfl
  have hBridge22 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0) = N3.frac (-597307501385717420815518625606502068970356253164003425590565188197571216948286805143125165106416510420969397348826977585823519288913812) (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-597307501385717420815518625606502068970356253164003425590565188197571216948286805143125165106416510420969397348826977585823519288913812 : Int) * (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 : Int) = (-1194615002771434841631037251213004137940712506328006851181130376395142433896573610286250330212833020841938794697653955171647038577827624 : Int) * 1 * 2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) = N3.frac (-1194615002771434841631037251213004137940712506328006851181130376395142433896573610286250330212833020841938794697653955171647038577827624) (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28020576278645589236538527400745992387911509837890322722918895894147679207557437270272101666477431318445720948101766207023503985625624124217475144718717637663801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (588302951 : Int) * (1718748461438226860303494521056582846365378023066619959870853855391568831729295270382637925420737670250401 : Int) * (28020576278645589236538527400745992387911509837890322722918895894147679207557437270272101666477431318445720948101766207023503985625624124217475144718717637663801 : Int) = (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351 : Int) * 2198434952601 * 12745692678099955871244014829567875008630783885800966654005651441758137900575370943259231683457438533613616050896912305110794877070366193440225591201 := rfl
  have hBridge32 : ((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) = N3.frac (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351) (28020576278645589236538527400745992387911509837890322722918895894147679207557437270272101666477431318445720948101766207023503985625624124217475144718717637663801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2198434952601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-588302951 : Int) * (-588302951 : Int) * (4833116240817761116665201 : Int) = (346100362155308401 : Int) * 2198434952601 * 2198434952601 := rfl
  have hBridge37 : (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) = N3.frac (346100362155308401) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G023082P05LogY ^ 2) = (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogY) := pow_two q11EdgeS004G023082P05LogY
  have hBridge39 : (q11EdgeS004G023082P05LogY ^ 2) = N3.frac (346100362155308401) (4833116240817761116665201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4833116240817761116665201 - (346100362155308401 : Int) * 1) * (4833116240817761116665201 : Int) = (4833115894717398961356800 : Int) * 1 * 4833116240817761116665201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2)) = N3.frac (4833115894717398961356800) (4833116240817761116665201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (28020576278645589236538527400745992387911509837890322722918895894147679207557437270272101666477431318445720948101766207023503985625624124217475144718717637663801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4833116240817761116665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (28020574272086856811183806008446821999035766265456757314995518422555561131632418382460140846367435990707781067147712085301258165600309466672080956576525765836800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4833115894717398961356800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351 : Int) * 4833116240817761116665201 * (28020574272086856811183806008446821999035766265456757314995518422555561131632418382460140846367435990707781067147712085301258165600309466672080956576525765836800 : Int) = (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351 : Int) * 28020576278645589236538527400745992387911509837890322722918895894147679207557437270272101666477431318445720948101766207023503985625624124217475144718717637663801 * (4833115894717398961356800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))) = N3.frac (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351) (28020574272086856811183806008446821999035766265456757314995518422555561131632418382460140846367435990707781067147712085301258165600309466672080956576525765836800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (28020574272086856811183806008446821999035766265456757314995518422555561131632418382460140846367435990707781067147712085301258165600309466672080956576525765836800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351 : Int) * (14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400 : Int) = (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351 : Int) * 1 * 28020574272086856811183806008446821999035766265456757314995518422555561131632418382460140846367435990707781067147712085301258165600309466672080956576525765836800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2)))) = N3.frac (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351) (14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G023082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G023082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G023082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((549461662413 : Int) * 1099511627776 - (1098923324825 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G023082P05LogUp - q11EdgeS004G023082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1098923324825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1098923324825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1098923324825 : Int) = (1 : Int) * 1099511627776 * (1098923324825 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G023082P05LogUp - q11EdgeS004G023082P05LogDown) / q11EdgeS004G023082P05LogDown) = N3.frac (1) (1098923324825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1078792109475343987230576531325202646962877001220085156627327459268389103567848107724715422585146285642249571085186915284098439375611914466875116828196241984716800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1194615002771434841631037251213004137940712506328006851181130376395142433896573610286250330212833020841938794697653955171647038577827624 : Int) * 14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400 - (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351 : Int) * 2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385) * (1078792109475343987230576531325202646962877001220085156627327459268389103567848107724715422585146285642249571085186915284098439375611914466875116828196241984716800 : Int) = (-577371275796249134448181713139779469943548607208012295377137407302577113043009709324090497499977986982410963903901856762461117049990176983053373844464682992347 : Int) * 2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 * 14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) = N3.frac (-577371275796249134448181713139779469943548607208012295377137407302577113043009709324090497499977986982410963903901856762461117049990176983053373844464682992347) (1078792109475343987230576531325202646962877001220085156627327459268389103567848107724715422585146285642249571085186915284098439375611914466875116828196241984716800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G023082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1078792109475343987230576531325202646962877001220085156627327459268389103567848107724715422585146285642249571085186915284098439375611914466875116828196241984716800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20576326550967101807223826052192738475091495537187293179079579530113012381894075541014011813834119522900573178962457948381394183647383012139799439014363136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-577371275796249134448181713139779469943548607208012295377137407302577113043009709324090497499977986982410963903901856762461117049990176983053373844464682992347 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1078792109475343987230576531325202646962877001220085156627327459268389103567848107724715422585146285642249571085186915284098439375611914466875116828196241984716800) * (20576326550967101807223826052192738475091495537187293179079579530113012381894075541014011813834119522900573178962457948381394183647383012139799439014363136000000000000000000000 : Int) = (14251410251948438581107551140049777430669773076614497206524026326445083150969647328812572256139301394484119701998913743868633169605076526760033931687477699752313124976212592337 : Int) * 1078792109475343987230576531325202646962877001220085156627327459268389103567848107724715422585146285642249571085186915284098439375611914466875116828196241984716800 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) + ((q11EdgeS004G023082P05LogK : Rat) * L2.lo)) = N3.frac (14251410251948438581107551140049777430669773076614497206524026326445083150969647328812572256139301394484119701998913743868633169605076526760033931687477699752313124976212592337) (20576326550967101807223826052192738475091495537187293179079579530113012381894075541014011813834119522900573178962457948381394183647383012139799439014363136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1194615002771434841631037251213004137940712506328006851181130376395142433896573610286250330212833020841938794697653955171647038577827624 : Int) * 14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400 + (1011144791890818566124010582349919326492731515200638591987524902016587204225966840716448790689537888005175817233351 : Int) * 2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385) * (359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600 : Int) = (-192457091932083044816060571046593156647849483830571448063692741401649143718477809814479052200544940301192017783157468654522548905625470264739540349129609685431 : Int) * 2232084090212827216827762913073511927846055791510129079813951314993784883843246455974747019983828421424661419010722553615137289242567261385 * 14010287136043428405591903004223410999517883132728378657497759211277780565816209191230070423183717995353890533573856042650629082800154733336040478288262882918400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) = N3.frac (-192457091932083044816060571046593156647849483830571448063692741401649143718477809814479052200544940301192017783157468654522548905625470264739540349129609685431) (359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1098923324825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-192457091932083044816060571046593156647849483830571448063692741401649143718477809814479052200544940301192017783157468654522548905625470264739540349129609685431 : Int) * 1098923324825 + (1 : Int) * 359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600) * (359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600 : Int) = (-192457091604856056634351546586682583370241391705908959415077527303234392574046858753456253049459978075562099271567870019036476035852799020898038525851233921463 : Int) * 359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600 * 1098923324825 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) + ((q11EdgeS004G023082P05LogUp - q11EdgeS004G023082P05LogDown) / q11EdgeS004G023082P05LogDown)) = N3.frac (-192457091604856056634351546586682583370241391705908959415077527303234392574046858753456253049459978075562099271567870019036476035852799020898038525851233921463) (359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G023082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6858775516989033935741275350730912825030498512395764393026526510037670793964691847004670604611373174300191059654152649460464727882461004046599813004787712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-192457091604856056634351546586682583370241391705908959415077527303234392574046858753456253049459978075562099271567870019036476035852799020898038525851233921463 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600) * (6858775516989033935741275350730912825030498512395764393026526510037670793964691847004670604611373174300191059654152649460464727882461004046599813004787712000000000000000000000 : Int) = (4750470083989054219861319836898147879690569557460922490472804090439713380161957057095722828830691344652871800237242338987270329682784111667638935695005758415660269950746224741 : Int) * 359597369825114662410192177108400882320959000406695052209109153089463034522616035908238474195048761880749857028395638428032813125203971488958372276065413994905600 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) + ((q11EdgeS004G023082P05LogUp - q11EdgeS004G023082P05LogDown) / q11EdgeS004G023082P05LogDown)) + ((q11EdgeS004G023082P05LogK : Rat) * L2.hi)) = N3.frac (4750470083989054219861319836898147879690569557460922490472804090439713380161957057095722828830691344652871800237242338987270329682784111667638935695005758415660269950746224741) (6858775516989033935741275350730912825030498512395764393026526510037670793964691847004670604611373174300191059654152649460464727882461004046599813004787712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20576326550967101807223826052192738475091495537187293179079579530113012381894075541014011813834119522900573178962457948381394183647383012139799439014363136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (761534924390 : Int) * 20576326550967101807223826052192738475091495537187293179079579530113012381894075541014011813834119522900573178962457948381394183647383012139799439014363136000000000000000000000 ≤ (14251410251948438581107551140049777430669773076614497206524026326445083150969647328812572256139301394484119701998913743868633169605076526760033931687477699752313124976212592337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8720623793494626458186040126383229144997638385906705785506318393469465156307795982607118782390291998420339135639653294008382439720713671124345272602709023844828679883573952512 rfl
  have hInt115 : (14251410251948438581107551140049777430669773076614497206524026326445083150969647328812572256139301394484119701998913743868633169605076526760033931687477699752313124976212592337 : Int) * 1099511627776 < ((761534924390 : Int)+1) * 20576326550967101807223826052192738475091495537187293179079579530113012381894075541014011813834119522900573178962457948381394183647383012139799439014363136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11855702757472475349037785925809509330093857151280587393573261136643547225586279558406893031443827524480234043322804654373011743926669341015454166411654112155171320116426047487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) + ((q11EdgeS004G023082P05LogK : Rat) * L2.lo))) = N3.frac (761534924390) 1099511627776 := root129_rdn_cert (761534924390 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6858775516989033935741275350730912825030498512395764393026526510037670793964691847004670604611373174300191059654152649460464727882461004046599813004787712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((761534924392 : Int)-1) * 6858775516989033935741275350730912825030498512395764393026526510037670793964691847004670604611373174300191059654152649460464727882461004046599813004787712000000000000000000000 < (4750470083989054219861319836898147879690569557460922490472804090439713380161957057095722828830691344652871800237242338987270329682784111667638935695005758415660269950746224741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910546415576286090863697122128248414064439698214803859625647573109965524812809868374536837331643801318518601231854040773798091642506451416222530370150831356560910863634006015 rfl
  have hInt119 : (4750470083989054219861319836898147879690569557460922490472804090439713380161957057095722828830691344652871800237242338987270329682784111667638935695005758415660269950746224741 : Int) * 1099511627776 ≤ (761534924392 : Int) * 6858775516989033935741275350730912825030498512395764393026526510037670793964691847004670604611373174300191059654152649460464727882461004046599813004787712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3948229101412747844877578228602664410966058814180960533400878936927705269151881978630133767279729372981672458422298608686666636239954552630377282634636880643439089136365993984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) + ((q11EdgeS004G023082P05LogUp - q11EdgeS004G023082P05LogDown) / q11EdgeS004G023082P05LogDown)) + ((q11EdgeS004G023082P05LogK : Rat) * L2.hi))) = N3.frac (761534924392) 1099511627776 := root129_rup_cert (761534924392 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G023082P05LogPositive.lo = N3.frac (380767462195) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G023082P05LogPositive.hi = N3.frac (95191865549) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (761534924390 : Int) * 549755813888 = (380767462195 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) + ((q11EdgeS004G023082P05LogK : Rat) * L2.lo))) = q11EdgeS004G023082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (761534924392 : Int) * 137438953472 = (95191865549 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G023082P05LogY * q11EdgeS004G023082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G023082P05LogY) * q11EdgeS004G023082P05LogP6) / ((1 : Rat) - (q11EdgeS004G023082P05LogY ^ 2))))) + ((q11EdgeS004G023082P05LogUp - q11EdgeS004G023082P05LogDown) / q11EdgeS004G023082P05LogDown)) + ((q11EdgeS004G023082P05LogK : Rat) * L2.hi))) = q11EdgeS004G023082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G023082P05LogValue : QI := ⟨((380767462195 : Rat) / 549755813888), ((95191865549 : Rat) / 137438953472)⟩
theorem q11EdgeS004G023082P05LogValue_exact : logI q11EdgeS004G023082P05LogArgument = q11EdgeS004G023082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P05LogArgument q11EdgeS004G023082P05LogK q11EdgeS004G023082P05LogPositive q11EdgeS004G023082P05LogValue q11EdgeS004G023082P05LogK_exact q11EdgeS004G023082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P05LogArgument = N3.frac (66646632155094941406075832453658134724969) (33341155543431286850044583150775006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33341155543431286850044583150775006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33341155543431286850044583150775006249999 rfl
  have hInt7 : (0 : Int) * 33341155543431286850044583150775006250000 < (66646632155094941406075832453658134724969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66646632155094941406075832453658134724968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P05LogPositive.lo = N3.frac (380767462195) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G023082P05LogPositive.hi = N3.frac (95191865549) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G023082P05LogValue.lo = N3.frac (380767462195) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G023082P05LogValue.hi = N3.frac (95191865549) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (380767462195 : Int) * 549755813888 = (380767462195 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G023082P05LogPositive.lo = q11EdgeS004G023082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95191865549 : Int) * 137438953472 = (95191865549 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G023082P05LogPositive.hi = q11EdgeS004G023082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P05AtanMagnitude : Rat := ((16328594933158389601 : Rat) / 11302024493750000000)
def q11EdgeS004G023082P05AtanReduced : Rat := ((11302024493750000000 : Rat) / 16328594933158389601)
def q11EdgeS004G023082P05AtanRatio : Rat := ((-3777686824475168803 : Rat) / 99220453213883558404)
def q11EdgeS004G023082P05AtanDown : Rat := ((-41862443227 : Rat) / 1099511627776)
def q11EdgeS004G023082P05AtanUp : Rat := ((-20931221613 : Rat) / 549755813888)
def q11EdgeS004G023082P05AtanIndex : Nat := 3
theorem q11EdgeS004G023082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P05AtanArgument = q11EdgeS004G023082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P05AtanArgument = N3.frac (16328594933158389601) (11302024493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11302024493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11302024493749999999 rfl
  have hInt5 : (0 : Int) * 11302024493750000000 ≤ (16328594933158389601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16328594933158389601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P05AtanMagnitude = N3.frac (16328594933158389601) (11302024493750000000) := rfl
  have hInt8 : (11302024493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11302024493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (16328594933158389601 : Int) * 11302024493750000000 = (16328594933158389601 : Int) * 11302024493750000000 := rfl
  have hBridge11 : q11EdgeS004G023082P05AtanArgument = q11EdgeS004G023082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P05AtanMagnitude = q11EdgeS004G023082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P05AtanMagnitude = N3.frac (16328594933158389601) (11302024493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11302024493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11302024493749999999 rfl
  have hInt5 : (1 : Int) * 11302024493750000000 < (16328594933158389601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5026570439408389600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11302024493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11302024493750000000 * (16328594933158389601 : Int) = (11302024493750000000 : Int) * 1 * (16328594933158389601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082P05AtanMagnitude) = N3.frac (11302024493750000000) (16328594933158389601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082P05AtanReduced = N3.frac (11302024493750000000) (16328594933158389601) := rfl
  have hInt14 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11302024493750000000 : Int) * 16328594933158389601 = (11302024493750000000 : Int) * 16328594933158389601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082P05AtanMagnitude) = q11EdgeS004G023082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082P05AtanIndex_exact : atIdx q11EdgeS004G023082P05AtanReduced = q11EdgeS004G023082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P05AtanReduced = N3.frac (11302024493750000000) (16328594933158389601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (16328594933158389601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16328594933158389600 rfl
  have hInt12 : (1 : Int) * 16328594933158389601 ≤ (11302024493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74087601016841610399 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (16328594933158389601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16328594933158389600 rfl
  have hInt24 : (3 : Int) * 16328594933158389601 ≤ (11302024493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41430411150524831197 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (16328594933158389601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16328594933158389600 rfl
  have hInt36 : (5 : Int) * 16328594933158389601 ≤ (11302024493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8773221284208051995 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G023082P05AtanIndex]
theorem q11EdgeS004G023082P05AtanRatio_exact : (q11EdgeS004G023082P05AtanReduced - (q11EdgeS004G023082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P05AtanReduced * ((q11EdgeS004G023082P05AtanIndex : Rat) / 4)) = q11EdgeS004G023082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P05AtanReduced = N3.frac (11302024493750000000) (16328594933158389601) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G023082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G023082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65314379732633558404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11302024493750000000 : Int) * 4 - (3 : Int) * 16328594933158389601) * (65314379732633558404 : Int) = (-3777686824475168803 : Int) * 16328594933158389601 * 4 := rfl
  have hBridge16 : (q11EdgeS004G023082P05AtanReduced - ((q11EdgeS004G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3777686824475168803) (65314379732633558404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11302024493750000000 : Int) * (3 : Int) * (16328594933158389601 : Int) = (8476518370312500000 : Int) * 16328594933158389601 * 4 := rfl
  have hBridge22 : (q11EdgeS004G023082P05AtanReduced * ((q11EdgeS004G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (8476518370312500000) (16328594933158389601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 16328594933158389601 + (8476518370312500000 : Int) * 1) * (16328594933158389601 : Int) = (24805113303470889601 : Int) * 1 * 16328594933158389601 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P05AtanReduced * ((q11EdgeS004G023082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24805113303470889601) (16328594933158389601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (65314379732633558404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16328594933158389601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99220453213883558404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24805113303470889601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3777686824475168803 : Int) * 16328594933158389601 * (99220453213883558404 : Int) = (-3777686824475168803 : Int) * 65314379732633558404 * (24805113303470889601 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P05AtanReduced - ((q11EdgeS004G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P05AtanReduced * ((q11EdgeS004G023082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3777686824475168803) (99220453213883558404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P05AtanRatio = N3.frac (-3777686824475168803) (99220453213883558404) := rfl
  have hInt35 : (99220453213883558404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (99220453213883558404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3777686824475168803 : Int) * 99220453213883558404 = (-3777686824475168803 : Int) * 99220453213883558404 := rfl
  have hBridge38 : ((q11EdgeS004G023082P05AtanReduced - ((q11EdgeS004G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P05AtanReduced * ((q11EdgeS004G023082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P05AtanDown_exact : rdn q11EdgeS004G023082P05AtanRatio = q11EdgeS004G023082P05AtanDown := by
  have hBridge1 : q11EdgeS004G023082P05AtanRatio = N3.frac (-3777686824475168803) (99220453213883558404) := rfl
  have hInt2 : 0 < (99220453213883558404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-41862443227 : Int) * 99220453213883558404 ≤ (-3777686824475168803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16768904397285257580 rfl
  have hInt4 : (-3777686824475168803 : Int) * 1099511627776 < ((-41862443227 : Int)+1) * 99220453213883558404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82451548816598300823 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P05AtanRatio) = N3.frac (-41862443227) 1099511627776 := root129_rdn_cert (-41862443227 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41862443227 : Int) * 1099511627776 = (-41862443227 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P05AtanRatio) = q11EdgeS004G023082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P05AtanUp_exact : rup q11EdgeS004G023082P05AtanRatio = q11EdgeS004G023082P05AtanUp := by
  have hBridge1 : q11EdgeS004G023082P05AtanRatio = N3.frac (-3777686824475168803) (99220453213883558404) := rfl
  have hInt2 : 0 < (99220453213883558404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-41862443226 : Int)-1) * 99220453213883558404 < (-3777686824475168803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16768904397285257579 rfl
  have hInt4 : (-3777686824475168803 : Int) * 1099511627776 ≤ (-41862443226 : Int) * 99220453213883558404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82451548816598300824 rfl
  have hBridge5 : (rup q11EdgeS004G023082P05AtanRatio) = N3.frac (-41862443226) 1099511627776 := root129_rup_cert (-41862443226 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P05AtanUp = N3.frac (-20931221613) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41862443226 : Int) * 549755813888 = (-20931221613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P05AtanRatio) = q11EdgeS004G023082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P05AtanH0 : Rat := ((813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G023082P05AtanH1 : Rat := ((224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G023082P05AtanH2 : Rat := ((111196239558534568003940966712084771326163593529791422296433645534134604583 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G023082P05AtanH3 : Rat := ((13138702131043680206957522036686848814715410578509 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G023082P05AtanH4 : Rat := ((1207491985307683339836925 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G023082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P05AtanP1 : Rat := ((1752464152933798173529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G023082P05AtanP2 : Rat := ((3071130607317974753497274693702096396313841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G023082P05AtanP3 : Rat := ((5382046298302555772527543876556793215846601828043989654062514889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G023082P05AtanP4 : Rat := ((9431843207205272444538629149691769370621109781059655194272228579568508086132568173281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G023082P05AtanP5 : Rat := ((16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G023082P05AtanP6 : Rat := ((28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G023082P05AtanH6_exact : hsum (-q11EdgeS004G023082P05AtanDown ^ 2) 6 0 = q11EdgeS004G023082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge8 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (-1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P05AtanH5_exact : hsum (-q11EdgeS004G023082P05AtanDown ^ 2) 5 1 = q11EdgeS004G023082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge8 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (-1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1752464152933798173529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH6)) = q11EdgeS004G023082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P05AtanDown ^ 2) 5 0 q11EdgeS004G023082P05AtanH6 q11EdgeS004G023082P05AtanH5 q11EdgeS004G023082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cdd41f485d5ea143 : q11EdgeS004G023082P05AtanH4 = N3.frac (1207491985307683339836925) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanH4_exact : hsum (-q11EdgeS004G023082P05AtanDown ^ 2) 4 2 = q11EdgeS004G023082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge8 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (-1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P05AtanH4 = N3.frac (1207491985307683339836925) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdd41f485d5ea143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1752464152933798173529 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-159314922993981652139 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH5) = N3.frac (-159314922993981652139) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-159314922993981652139 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207491985307683339836925 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH5)) = N3.frac (1207491985307683339836925) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207491985307683339836925 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207491985307683339836925 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH5)) = q11EdgeS004G023082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P05AtanDown ^ 2) 4 1 q11EdgeS004G023082P05AtanH5 q11EdgeS004G023082P05AtanH4 q11EdgeS004G023082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2bd219454a5128f : q11EdgeS004G023082P05AtanH3 = N3.frac (13138702131043680206957522036686848814715410578509) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanH3_exact : hsum (-q11EdgeS004G023082P05AtanDown ^ 2) 3 3 = q11EdgeS004G023082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge8 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (-1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P05AtanH3 = N3.frac (13138702131043680206957522036686848814715410578509) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2bd219454a5128f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P05AtanH4 = N3.frac (1207491985307683339836925) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdd41f485d5ea143
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1752464152933798173529 : Int) * (1207491985307683339836925 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2116086419206579553663065394242623169711758325 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH4) = N3.frac (-2116086419206579553663065394242623169711758325) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2116086419206579553663065394242623169711758325 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13138702131043680206957522036686848814715410578509 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH4)) = N3.frac (13138702131043680206957522036686848814715410578509) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13138702131043680206957522036686848814715410578509 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13138702131043680206957522036686848814715410578509 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH4)) = q11EdgeS004G023082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P05AtanDown ^ 2) 3 2 q11EdgeS004G023082P05AtanH4 q11EdgeS004G023082P05AtanH3 q11EdgeS004G023082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_92a8b80bb4e59981 : q11EdgeS004G023082P05AtanH2 = N3.frac (111196239558534568003940966712084771326163593529791422296433645534134604583) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanH2_exact : hsum (-q11EdgeS004G023082P05AtanDown ^ 2) 2 4 = q11EdgeS004G023082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge8 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (-1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P05AtanH2 = N3.frac (111196239558534568003940966712084771326163593529791422296433645534134604583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92a8b80bb4e59981
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P05AtanH3 = N3.frac (13138702131043680206957522036686848814715410578509) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2bd219454a5128f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1752464152933798173529 : Int) * (13138702131043680206957522036686848814715410578509 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-23025104500728951961355166943819034193578394674514413045509029460088261 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH3) = N3.frac (-23025104500728951961355166943819034193578394674514413045509029460088261) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-23025104500728951961355166943819034193578394674514413045509029460088261 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111196239558534568003940966712084771326163593529791422296433645534134604583 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH3)) = N3.frac (111196239558534568003940966712084771326163593529791422296433645534134604583) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111196239558534568003940966712084771326163593529791422296433645534134604583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111196239558534568003940966712084771326163593529791422296433645534134604583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH3)) = q11EdgeS004G023082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P05AtanDown ^ 2) 2 3 q11EdgeS004G023082P05AtanH3 q11EdgeS004G023082P05AtanH2 q11EdgeS004G023082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc80f2cf2245184e : q11EdgeS004G023082P05AtanH1 = N3.frac (224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanH1_exact : hsum (-q11EdgeS004G023082P05AtanDown ^ 2) 1 5 = q11EdgeS004G023082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge8 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (-1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P05AtanH1 = N3.frac (224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc80f2cf2245184e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P05AtanH2 = N3.frac (111196239558534568003940966712084771326163593529791422296433645534134604583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_92a8b80bb4e59981
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1752464152933798173529 : Int) * (111196239558534568003940966712084771326163593529791422296433645534134604583 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-194867423767370981482765455773042984923902545224645806380367873433986651884720309999240032683407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH2) = N3.frac (-194867423767370981482765455773042984923902545224645806380367873433986651884720309999240032683407) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-194867423767370981482765455773042984923902545224645806380367873433986651884720309999240032683407 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH2)) = N3.frac (224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH2)) = q11EdgeS004G023082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P05AtanDown ^ 2) 1 4 q11EdgeS004G023082P05AtanH2 q11EdgeS004G023082P05AtanH1 q11EdgeS004G023082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_66a31ad1cd7ecabe : q11EdgeS004G023082P05AtanH0 = N3.frac (813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanH0_exact : hsum (-q11EdgeS004G023082P05AtanDown ^ 2) 0 6 = q11EdgeS004G023082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge8 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (-1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P05AtanH0 = N3.frac (813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66a31ad1cd7ecabe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P05AtanH1 = N3.frac (224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dc80f2cf2245184e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1752464152933798173529 : Int) * (224083771347928187669994513692029929048360072302223895038059000947899084555082537442411779095657073 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-392698776541457884764179195306451633851422631247537582560556130093486866422885661116371614345248873657987094143530220617 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH1) = N3.frac (-392698776541457884764179195306451633851422631247537582560556130093486866422885661116371614345248873657987094143530220617) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-392698776541457884764179195306451633851422631247537582560556130093486866422885661116371614345248873657987094143530220617 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH1)) = N3.frac (813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P05AtanDown ^ 2)) * q11EdgeS004G023082P05AtanH1)) = q11EdgeS004G023082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P05AtanDown ^ 2) 0 5 q11EdgeS004G023082P05AtanH1 q11EdgeS004G023082P05AtanH0 q11EdgeS004G023082P05AtanH1_exact hBridge33
theorem q11EdgeS004G023082P05AtanP0_exact : (q11EdgeS004G023082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_24f13960b08f87b3 : q11EdgeS004G023082P05AtanP1 = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanP1_exact : (q11EdgeS004G023082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P05AtanP1 = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24f13960b08f87b3
  have hBridge2 : q11EdgeS004G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge10 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1752464152933798173529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P05AtanP0 * (q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1752464152933798173529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1752464152933798173529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P05AtanP0 * (q11EdgeS004G023082P05AtanDown ^ 2)) = q11EdgeS004G023082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05AtanDown ^ 2) 0 q11EdgeS004G023082P05AtanP0 q11EdgeS004G023082P05AtanP1 q11EdgeS004G023082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f31f671866477ce9 : q11EdgeS004G023082P05AtanP2 = N3.frac (3071130607317974753497274693702096396313841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanP2_exact : (q11EdgeS004G023082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P05AtanP2 = N3.frac (3071130607317974753497274693702096396313841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f31f671866477ce9
  have hBridge2 : q11EdgeS004G023082P05AtanP1 = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24f13960b08f87b3
  have hBridge3 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge10 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1752464152933798173529 : Int) * (1752464152933798173529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3071130607317974753497274693702096396313841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P05AtanP1 * (q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (3071130607317974753497274693702096396313841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3071130607317974753497274693702096396313841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3071130607317974753497274693702096396313841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P05AtanP1 * (q11EdgeS004G023082P05AtanDown ^ 2)) = q11EdgeS004G023082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05AtanDown ^ 2) 1 q11EdgeS004G023082P05AtanP1 q11EdgeS004G023082P05AtanP2 q11EdgeS004G023082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1cc0c8d1b7a5956 : q11EdgeS004G023082P05AtanP3 = N3.frac (5382046298302555772527543876556793215846601828043989654062514889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanP3_exact : (q11EdgeS004G023082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P05AtanP3 = N3.frac (5382046298302555772527543876556793215846601828043989654062514889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1cc0c8d1b7a5956
  have hBridge2 : q11EdgeS004G023082P05AtanP2 = N3.frac (3071130607317974753497274693702096396313841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f31f671866477ce9
  have hBridge3 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge10 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3071130607317974753497274693702096396313841 : Int) * (1752464152933798173529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5382046298302555772527543876556793215846601828043989654062514889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P05AtanP2 * (q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (5382046298302555772527543876556793215846601828043989654062514889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5382046298302555772527543876556793215846601828043989654062514889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5382046298302555772527543876556793215846601828043989654062514889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P05AtanP2 * (q11EdgeS004G023082P05AtanDown ^ 2)) = q11EdgeS004G023082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05AtanDown ^ 2) 2 q11EdgeS004G023082P05AtanP2 q11EdgeS004G023082P05AtanP3 q11EdgeS004G023082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7925ad7910cff29c : q11EdgeS004G023082P05AtanP4 = N3.frac (9431843207205272444538629149691769370621109781059655194272228579568508086132568173281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanP4_exact : (q11EdgeS004G023082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P05AtanP4 = N3.frac (9431843207205272444538629149691769370621109781059655194272228579568508086132568173281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7925ad7910cff29c
  have hBridge2 : q11EdgeS004G023082P05AtanP3 = N3.frac (5382046298302555772527543876556793215846601828043989654062514889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1cc0c8d1b7a5956
  have hBridge3 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge10 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5382046298302555772527543876556793215846601828043989654062514889 : Int) * (1752464152933798173529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9431843207205272444538629149691769370621109781059655194272228579568508086132568173281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P05AtanP3 * (q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (9431843207205272444538629149691769370621109781059655194272228579568508086132568173281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9431843207205272444538629149691769370621109781059655194272228579568508086132568173281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9431843207205272444538629149691769370621109781059655194272228579568508086132568173281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P05AtanP3 * (q11EdgeS004G023082P05AtanDown ^ 2)) = q11EdgeS004G023082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05AtanDown ^ 2) 3 q11EdgeS004G023082P05AtanP3 q11EdgeS004G023082P05AtanP4 q11EdgeS004G023082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f0f1f6e7db24e845 : q11EdgeS004G023082P05AtanP5 = N3.frac (16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanP5_exact : (q11EdgeS004G023082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P05AtanP5 = N3.frac (16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0f1f6e7db24e845
  have hBridge2 : q11EdgeS004G023082P05AtanP4 = N3.frac (9431843207205272444538629149691769370621109781059655194272228579568508086132568173281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7925ad7910cff29c
  have hBridge3 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge10 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9431843207205272444538629149691769370621109781059655194272228579568508086132568173281 : Int) * (1752464152933798173529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P05AtanP4 * (q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P05AtanP4 * (q11EdgeS004G023082P05AtanDown ^ 2)) = q11EdgeS004G023082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05AtanDown ^ 2) 4 q11EdgeS004G023082P05AtanP4 q11EdgeS004G023082P05AtanP5 q11EdgeS004G023082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_29da878c57d34851 : q11EdgeS004G023082P05AtanP6 = N3.frac (28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanP6_exact : (q11EdgeS004G023082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P05AtanP6 = N3.frac (28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_29da878c57d34851
  have hBridge2 : q11EdgeS004G023082P05AtanP5 = N3.frac (16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0f1f6e7db24e845
  have hBridge3 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-41862443227 : Int) * (-41862443227 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1752464152933798173529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P05AtanDown ^ 2) = (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanDown) := pow_two q11EdgeS004G023082P05AtanDown
  have hBridge10 : (q11EdgeS004G023082P05AtanDown ^ 2) = N3.frac (1752464152933798173529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16528967116719386024347544665346072522532749437373912487287179413445614759078920941129136296283873779278649 : Int) * (1752464152933798173529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P05AtanP5 * (q11EdgeS004G023082P05AtanDown ^ 2)) = N3.frac (28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P05AtanP5 * (q11EdgeS004G023082P05AtanDown ^ 2)) = q11EdgeS004G023082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P05AtanDown ^ 2) 5 q11EdgeS004G023082P05AtanP5 q11EdgeS004G023082P05AtanP6 q11EdgeS004G023082P05AtanP5_exact hBridge19
def q11EdgeS004G023082P05AtanSeries : QI := ⟨((-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553 : Rat) / (4095 * 2 ^ 520)), ((-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G023082P05AtanShifted : QI := ⟨((811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919 : Rat) / (390529632568359375 * 2 ^ 520)), ((811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G023082P05AtanPositive : QI := ⟨((1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919 : Rat) / (390529632568359375 * 2 ^ 520)), ((1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G023082P05AtanValue : QI := ⟨((1061414107381 : Rat) / 1099511627776), ((1061414107383 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ce254a1d66f7ffe8 : q11EdgeS004G023082P05AtanSeries.lo = N3.frac (-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd2f990d69d87042 : q11EdgeS004G023082P05AtanSeries.hi = N3.frac (-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanSeries_exact : atser q11EdgeS004G023082P05AtanRatio = q11EdgeS004G023082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P05AtanRatio q11EdgeS004G023082P05AtanDown q11EdgeS004G023082P05AtanUp q11EdgeS004G023082P05AtanH0 q11EdgeS004G023082P05AtanP6 q11EdgeS004G023082P05AtanSeries
    q11EdgeS004G023082P05AtanDown_exact q11EdgeS004G023082P05AtanUp_exact q11EdgeS004G023082P05AtanH0_exact q11EdgeS004G023082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P05AtanDown = N3.frac (-41862443227) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P05AtanUp = N3.frac (-20931221613) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082P05AtanH0 = N3.frac (813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66a31ad1cd7ecabe
  have hBridge7 : q11EdgeS004G023082P05AtanP6 = N3.frac (28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_29da878c57d34851
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-41862443227 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41862443226 rfl
  have hBridge11 : q11EdgeS004G023082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-41862443227 : Int) * (813016012820834747856850359985642288780005902109957868959097141180210514068882090647221914668898168028651512077271930192823 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-34034836679354098754906258117933462849183336169803030800662109657834566421117061287076395088096988061743730433702501014737760000359821 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanH0) = N3.frac (-34034836679354098754906258117933462849183336169803030800662109657834566421117061287076395088096988061743730433702501014737760000359821) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G023082P05AtanDown) = N3.frac (41862443227) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-41862443227) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (41862443227 : Int) * (28966422357072243155032335243199854702146765697230605775662299502117280235261570094773375507150116822273773916677824923346682321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1212605211412240301015080493467685155283267974021987305410481311231655010144286681587331441599224098038853509637958874303446115501667089867 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G023082P05AtanDown) * q11EdgeS004G023082P05AtanP6) = N3.frac (1212605211412240301015080493467685155283267974021987305410481311231655010144286681587331441599224098038853509637958874303446115501667089867) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1212605211412240301015080493467685155283267974021987305410481311231655010144286681587331441599224098038853509637958874303446115501667089867 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1212605211412240301015080493467685155283267974021987305410481311231655010144286681587331441599224098038853509637958874303446115501667089867 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G023082P05AtanDown) * q11EdgeS004G023082P05AtanP6) / (13 : Rat)) = N3.frac (1212605211412240301015080493467685155283267974021987305410481311231655010144286681587331441599224098038853509637958874303446115501667089867) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-34034836679354098754906258117933462849183336169803030800662109657834566421117061287076395088096988061743730433702501014737760000359821 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1212605211412240301015080493467685155283267974021987305410481311231655010144286681587331441599224098038853509637958874303446115501667089867 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanH0) - (((-q11EdgeS004G023082P05AtanDown) * q11EdgeS004G023082P05AtanP6) / (13 : Rat))) = N3.frac (-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-34034836679354098754906258117933462849183336169803030800662109657834566421117061287076395088096988061743730433702501014737760000359821 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1212605211412240301015080493467685155283267974021987305410481311231655010144286681587331441599224098038853509637958874303446115501667089867 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-534892706764496571119076093305556022210577108319047333210353532935631387978911761500878875492702410043331702337193738067690670047874106215746696187390229100343 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanH0) + (((-q11EdgeS004G023082P05AtanDown) * q11EdgeS004G023082P05AtanP6) / (13 : Rat))) = N3.frac (-534892706764496571119076093305556022210577108319047333210353532935631387978911761500878875492702410043331702337193738067690670047874106215746696187390229100343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-20931221613 : Int) * 1099511627776 - (-41862443227 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G023082P05AtanUp - q11EdgeS004G023082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-534892706764496571119076093305556022210577108319047333210353532935631387978911761500878875492702410043331702337193738067690670047874106215746696187390229100343 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanH0) + (((-q11EdgeS004G023082P05AtanDown) * q11EdgeS004G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P05AtanUp - q11EdgeS004G023082P05AtanDown)) = N3.frac (-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G023082P05AtanSeries.lo = N3.frac (-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce254a1d66f7ffe8
  have hBridge53 : q11EdgeS004G023082P05AtanSeries.hi = N3.frac (-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd2f990d69d87042
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanH0) - (((-q11EdgeS004G023082P05AtanDown) * q11EdgeS004G023082P05AtanP6) / (13 : Rat))) = q11EdgeS004G023082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G023082P05AtanDown * q11EdgeS004G023082P05AtanH0) + (((-q11EdgeS004G023082P05AtanDown) * q11EdgeS004G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P05AtanUp - q11EdgeS004G023082P05AtanDown)) = q11EdgeS004G023082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8ee9a5f8bf1a32ac : q11EdgeS004G023082P05AtanShifted.lo = N3.frac (811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e25fd5ea3a8c1ba : q11EdgeS004G023082P05AtanShifted.hi = N3.frac (811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanShifted_exact : atanS q11EdgeS004G023082P05AtanReduced = q11EdgeS004G023082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P05AtanReduced q11EdgeS004G023082P05AtanRatio q11EdgeS004G023082P05AtanIndex q11EdgeS004G023082P05AtanSeries q11EdgeS004G023082P05AtanShifted
    q11EdgeS004G023082P05AtanIndex_exact q11EdgeS004G023082P05AtanRatio_exact q11EdgeS004G023082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P05AtanSeries.lo = N3.frac (-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce254a1d66f7ffe8
  have hBridge9 : q11EdgeS004G023082P05AtanSeries.hi = N3.frac (-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd2f990d69d87042
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-534892706764496571883017376495267411850077819203688981038812356569483390387514987576821531883603019443350510544704919832168381119788197026917748953440495716553 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G023082P05AtanSeries.lo) = N3.frac (811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-534892706751713010805532105118048381554574092297006823816140476072863140229245864230411935278309756551286702715294246784748509927117246755340010659060970829623 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G023082P05AtanSeries.hi) = N3.frac (811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P05AtanShifted.lo = N3.frac (811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ee9a5f8bf1a32ac
  have hBridge21 : q11EdgeS004G023082P05AtanShifted.hi = N3.frac (811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e25fd5ea3a8c1ba
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G023082P05AtanSeries.lo) = q11EdgeS004G023082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G023082P05AtanSeries.hi) = q11EdgeS004G023082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ed581bb0eb8ba6b2 : q11EdgeS004G023082P05AtanPositive.lo = N3.frac (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9d0b75224293236 : q11EdgeS004G023082P05AtanPositive.hi = N3.frac (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P05AtanPositive_exact : atanP q11EdgeS004G023082P05AtanMagnitude = q11EdgeS004G023082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P05AtanMagnitude q11EdgeS004G023082P05AtanReduced q11EdgeS004G023082P05AtanShifted q11EdgeS004G023082P05AtanPositive
    q11EdgeS004G023082P05AtanReduced_exact q11EdgeS004G023082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P05AtanMagnitude = N3.frac (16328594933158389601) (11302024493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11302024493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11302024493749999999 rfl
  have hInt7 : (1 : Int) * 11302024493750000000 < (16328594933158389601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5026570439408389600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082P05AtanShifted.lo = N3.frac (811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ee9a5f8bf1a32ac
  have hBridge24 : q11EdgeS004G023082P05AtanShifted.hi = N3.frac (811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e25fd5ea3a8c1ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (811571940245762896202080521762799879001902508466601970066362339245370625614599001137183135289684253436130056437208809059887083040179307309340058333713162405529988104127083641 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P05AtanShifted.hi) = N3.frac (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (811571940244543760813559237222019196086507804716678139096072055157840139699986775864137405054269751897015605153404392284304208228029781921727835131502836714770687364559702919 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P05AtanShifted.lo) = N3.frac (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082P05AtanPositive.lo = N3.frac (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed581bb0eb8ba6b2
  have hBridge46 : q11EdgeS004G023082P05AtanPositive.hi = N3.frac (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9d0b75224293236
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P05AtanShifted.hi) = q11EdgeS004G023082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P05AtanShifted.lo) = q11EdgeS004G023082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082P05AtanValue_exact : atanI q11EdgeS004G023082P05AtanArgument = q11EdgeS004G023082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P05AtanArgument q11EdgeS004G023082P05AtanMagnitude q11EdgeS004G023082P05AtanPositive q11EdgeS004G023082P05AtanValue
    q11EdgeS004G023082P05AtanMagnitude_exact q11EdgeS004G023082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P05AtanArgument = N3.frac (16328594933158389601) (11302024493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11302024493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11302024493749999999 rfl
  have hInt7 : (0 : Int) * 11302024493750000000 ≤ (16328594933158389601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16328594933158389601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P05AtanPositive.lo = N3.frac (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed581bb0eb8ba6b2
  have hBridge10 : q11EdgeS004G023082P05AtanPositive.hi = N3.frac (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9d0b75224293236
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1061414107381 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 860464355948402540474485502490772593756001317827353910422645163579597785633894043594558148972345375068617187723828122363600353305488735392059917788960505467547149929906438144 rfl
  have hInt13 : (1294007421432464097431825717134054526173500474618118626105254235906685479311282967281781041773941869426295109562596017704679209274341792273123920937070014334786822780613462919 : Int) * 1099511627776 < ((1061414107381 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 479989097985067555295915678360129259076713600027281120870762651655769003993820186630140953835112377284670909426407726714674113250051333063278114258888966532452850070093561855 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P05AtanPositive.lo) = N3.frac (1061414107381) 1099511627776 := root129_rdn_cert (1061414107381 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1061414107383 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 860464444896516991222073322806076826120967310959034511225892225362796577740486678936934447094863931174349549524610700799187993401116685672131949993577338907055716003559243775 rfl
  have hInt17 : (1294007421433683232827049268944502559567747184272296966339708094583489140382362231631003605957494942116533056360437723242028524572242496906127516472058040367822813680420091001 : Int) * 1099511627776 ≤ (1061414107383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 479989009036953104548327858044825026711747606895600520067515589872570211887227551287764655712593821178938547625625148279086473154423382783206082054272133092944283996440756224 rfl
  have hBridge18 : (rup q11EdgeS004G023082P05AtanPositive.hi) = N3.frac (1061414107383) 1099511627776 := root129_rup_cert (1061414107383 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P05AtanValue.lo = N3.frac (1061414107381) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G023082P05AtanValue.hi = N3.frac (1061414107383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1061414107381 : Int) * 1099511627776 = (1061414107381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P05AtanPositive.lo) = q11EdgeS004G023082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1061414107383 : Int) * 1099511627776 = (1061414107383 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P05AtanPositive.hi) = q11EdgeS004G023082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P05 : EV := ⟨⟨((18514118461 : Rat) / 1099511627776), ((289283101 : Rat) / 17179869184)⟩, ⟨((380767462195 : Rat) / 1099511627776), ((95191865549 : Rat) / 274877906944)⟩, ⟨((1061414107381 : Rat) / 1099511627776), ((1061414107383 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G023082P05AtU_exact : edge q11EdgeS004G023082P05U q11EdgeS004G023082Y = q11EdgeS004G023082P05 := by
  refine q11Edge082_exact q11EdgeS004G023082P05U q11EdgeS004G023082Y q11EdgeS004G023082P05LogArgument q11EdgeS004G023082P05AtanArgument q11EdgeS004G023082P05LogValue q11EdgeS004G023082P05AtanValue q11EdgeS004G023082P05
    q11EdgeS004G023082P05LogArgument_exact q11EdgeS004G023082P05AtanArgument_exact q11EdgeS004G023082P05LogValue_exact q11EdgeS004G023082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P05U = N3.frac (212271734131059064813) (182595606583048122500) := rfl
  have hBridge5 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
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
  have hInt17 : 0 < (182595606583048122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182595606583048122499 rfl
  have hInt18 : (0 : Int) * 182595606583048122500 ≤ (212271734131059064813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212271734131059064813 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P05LogValue.lo = N3.frac (380767462195) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G023082P05LogValue.hi = N3.frac (95191865549) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (380767462195 : Int) * (1099511627776 : Int) = (380767462195 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.lo) = N3.frac (380767462195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (95191865549 : Int) * (274877906944 : Int) = (95191865549 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.hi) = N3.frac (95191865549) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P05AtanValue.lo = N3.frac (1061414107381) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G023082P05AtanValue.hi = N3.frac (1061414107383) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((380767462195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-718744165581 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.lo) - (1 : Rat)) = N3.frac (-718744165581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (212271734131059064813 : Int) * (-718744165581 : Int) * (200765992618873342497715650560000 : Int) = (-152569070424459925634845882801353 : Int) * 182595606583048122500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.lo) - (1 : Rat))) = N3.frac (-152569070424459925634845882801353) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (1061414107381 : Int) * (2509574907735916781221445632 : Int) = (1949370838940176382797421875 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P05AtanValue.lo) = N3.frac (1949370838940176382797421875) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-152569070424459925634845882801353 : Int) * 2509574907735916781221445632 + (1949370838940176382797421875 : Int) * 200765992618873342497715650560000) * (200765992618873342497715650560000 : Int) = (3380596690754184988947867198647 : Int) * 200765992618873342497715650560000 * 2509574907735916781221445632 := rfl
  have hBridge57 : ((q11EdgeS004G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P05AtanValue.lo)) = N3.frac (3380596690754184988947867198647) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((95191865549 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-179686041395 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.hi) - (1 : Rat)) = N3.frac (-179686041395) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (182595606583048122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10038299630943667124885782528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (212271734131059064813 : Int) * (-179686041395 : Int) * (10038299630943667124885782528000 : Int) = (-7628453521212382695035741186827 : Int) * 182595606583048122500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.hi) - (1 : Rat))) = N3.frac (-7628453521212382695035741186827) (10038299630943667124885782528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (1061414107383 : Int) * (2509574907735916781221445632 : Int) = (1949370838943849540757890625 : Int) * 73038242633219249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P05AtanValue.hi) = N3.frac (1949370838943849540757890625) (2509574907735916781221445632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10038299630943667124885782528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2509574907735916781221445632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10038299630943667124885782528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7628453521212382695035741186827 : Int) * 2509574907735916781221445632 + (1949370838943849540757890625 : Int) * 10038299630943667124885782528000) * (10038299630943667124885782528000 : Int) = (169029834563015467995821313173 : Int) * 10038299630943667124885782528000 * 2509574907735916781221445632 := rfl
  have hBridge77 : ((q11EdgeS004G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P05AtanValue.hi)) = N3.frac (169029834563015467995821313173) (10038299630943667124885782528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (200765992618873342497715650560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (18514118461 : Int) * 200765992618873342497715650560000 ≤ (3380596690754184988947867198647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19220138924560856826319126659072 rfl
  have hInt80 : (3380596690754184988947867198647 : Int) * 1099511627776 < ((18514118461 : Int)+1) * 200765992618873342497715650560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181545853694312485671396523900927 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P05AtanValue.lo))) = N3.frac (18514118461) 1099511627776 := root129_rdn_cert (18514118461 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10038299630943667124885782528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((18514118464 : Int)-1) * 10038299630943667124885782528000 < (169029834563015467995821313173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8708889233377931345031487029247 rfl
  have hInt84 : (169029834563015467995821313173 : Int) * 1099511627776 ≤ (18514118464 : Int) * 10038299630943667124885782528000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1329410397565735779854295498752 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P05AtanValue.hi))) = N3.frac (18514118464) 1099511627776 := root129_rup_cert (18514118464 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P05.g.lo = N3.frac (18514118461) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18514118461 : Int) * 1099511627776 = (18514118461 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P05AtanValue.lo))) = q11EdgeS004G023082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P05.g.hi = N3.frac (289283101) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18514118464 : Int) * 17179869184 = (289283101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P05AtanValue.hi))) = q11EdgeS004G023082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P05.l.lo = N3.frac (380767462195) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (380767462195 : Int) * 1099511627776 = (380767462195 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.lo) = q11EdgeS004G023082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P05.l.hi = N3.frac (95191865549) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (95191865549 : Int) * 274877906944 = (95191865549 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P05LogValue.hi) = q11EdgeS004G023082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P05.a.lo = N3.frac (1061414107381) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1061414107381 : Int) * 1099511627776 = (1061414107381 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G023082P05AtanValue.lo = q11EdgeS004G023082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P05.a.hi = N3.frac (1061414107383) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1061414107383 : Int) * 1099511627776 = (1061414107383 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G023082P05AtanValue.hi = q11EdgeS004G023082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P05_exact : edge (q11EdgeS004G023082X - pinnedEdge 5) q11EdgeS004G023082Y = q11EdgeS004G023082P05 := by
  rw [q11EdgeS004G023082P05U_exact]
  exact q11EdgeS004G023082P05AtU_exact

end Li2Lean.P0.Q11Data
end
