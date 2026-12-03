/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082P07U : Rat := ((1278558465535085227 : Rat) / 1002228304944255625)
def q11EdgeS001G021082P07LogArgument : Rat := ((1646397203749602641303409310153641529 : Rat) / 1004461575231435844064038685344140625)
def q11EdgeS001G021082P07AtanArgument : Rat := ((1278558465535085227 : Rat) / 108099278250000000)
theorem q11EdgeS001G021082P07U_exact : q11EdgeS001G021082X - pinnedEdge 7 = q11EdgeS001G021082P07U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1002228304944255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (36 : Int) * 8017826439554045000) * (1002228304944255625 : Int) = (1278558465535085227 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 7) = N3.frac (1278558465535085227) (1002228304944255625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P07U = N3.frac (1278558465535085227) (1002228304944255625) := rfl
  have hInt9 : (1002228304944255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1002228304944255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1278558465535085227 : Int) * 1002228304944255625 = (1278558465535085227 : Int) * 1002228304944255625 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 7) = q11EdgeS001G021082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P07LogArgument_exact : q11EdgeS001G021082P07U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P07LogArgument := by
  have hBridge1 : q11EdgeS001G021082P07U = N3.frac (1278558465535085227) (1002228304944255625) := rfl
  have hInt2 : (1002228304944255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1002228304944255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004461575231435844064038685344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278558465535085227 : Int) * (1278558465535085227 : Int) * (1004461575231435844064038685344140625 : Int) = (1634711749791431718240909310153641529 : Int) * 1002228304944255625 * 1002228304944255625 := rfl
  have hBridge6 : (q11EdgeS001G021082P07U * q11EdgeS001G021082P07U) = N3.frac (1634711749791431718240909310153641529) (1004461575231435844064038685344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07U ^ 2) = (q11EdgeS001G021082P07U * q11EdgeS001G021082P07U) := pow_two q11EdgeS001G021082P07U
  have hBridge8 : (q11EdgeS001G021082P07U ^ 2) = N3.frac (1634711749791431718240909310153641529) (1004461575231435844064038685344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (1004461575231435844064038685344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1004461575231435844064038685344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1634711749791431718240909310153641529 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 1004461575231435844064038685344140625) * (1004461575231435844064038685344140625 : Int) = (1646397203749602641303409310153641529 : Int) * 1004461575231435844064038685344140625 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P07U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (1646397203749602641303409310153641529) (1004461575231435844064038685344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P07LogArgument = N3.frac (1646397203749602641303409310153641529) (1004461575231435844064038685344140625) := rfl
  have hInt23 : (1004461575231435844064038685344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1004461575231435844064038685344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1646397203749602641303409310153641529 : Int) * 1004461575231435844064038685344140625 = (1646397203749602641303409310153641529 : Int) * 1004461575231435844064038685344140625 := rfl
  have hBridge26 : ((q11EdgeS001G021082P07U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P07AtanArgument_exact : q11EdgeS001G021082P07U / q11EdgeS001G021082Y = q11EdgeS001G021082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P07U = N3.frac (1278558465535085227) (1002228304944255625) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (1002228304944255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108099278250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1278558465535085227 : Int) * 1603565287910809 * (108099278250000000 : Int) = (1278558465535085227 : Int) * 1002228304944255625 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P07U / q11EdgeS001G021082Y) = N3.frac (1278558465535085227) (108099278250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P07AtanArgument = N3.frac (1278558465535085227) (108099278250000000) := rfl
  have hInt10 : (108099278250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (108099278250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1278558465535085227 : Int) * 108099278250000000 = (1278558465535085227 : Int) * 108099278250000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P07U / q11EdgeS001G021082Y) = q11EdgeS001G021082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P07LogK : Int := 1
def q11EdgeS001G021082P07LogDown : Rat := ((450548063285 : Rat) / 549755813888)
def q11EdgeS001G021082P07LogUp : Rat := ((901096126571 : Rat) / 1099511627776)
def q11EdgeS001G021082P07LogY : Rat := ((-99207750603 : Rat) / 1000303877173)
theorem q11EdgeS001G021082P07LogK_exact : logRed q11EdgeS001G021082P07LogArgument = q11EdgeS001G021082P07LogK := by
  have hBridge1 : q11EdgeS001G021082P07LogArgument = N3.frac (1646397203749602641303409310153641529) (1004461575231435844064038685344140625) := rfl
  have hInt2 : (1004461575231435844064038685344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (206403141265420458987115627102039944 : Int) * 1646397203749602641303409310153641529 + (-338312149517740294127712940139225879 : Int) * 1004461575231435844064038685344140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P07LogArgument.num = (1646397203749602641303409310153641529 : Int) ∧ q11EdgeS001G021082P07LogArgument.den = (1004461575231435844064038685344140625 : Nat) := N3.canonical hInt2 (206403141265420458987115627102039944) (-338312149517740294127712940139225879) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 120 ≤ 1646397203749602641303409310153641529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1646397203749602641303409310153641529 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1646397203749602641303409310153641529 = 120 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 119 ≤ 1004461575231435844064038685344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1004461575231435844064038685344140625 : Nat) < 2 ^ (119 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1004461575231435844064038685344140625 = 119 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1004461575231435844064038685344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2008923150462871688128077370688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1646397203749602641303409310153641529 : Int) * 1 * (2008923150462871688128077370688281250 : Int) = (1646397203749602641303409310153641529 : Int) * 1004461575231435844064038685344140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P07LogArgument / pow2z (1 : Int)) = N3.frac (1646397203749602641303409310153641529) (2008923150462871688128077370688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2008923150462871688128077370688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2008923150462871688128077370688281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1646397203749602641303409310153641529 : Int) * 3 ≤ (4 : Int) * 2008923150462871688128077370688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3096500990602678828602081552292200413 rfl
  have hBridge42 : (q11EdgeS001G021082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2008923150462871688128077370688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2008923150462871688128077370688281249 rfl
  have hInt45 : (2 : Int) * 2008923150462871688128077370688281250 ≤ (1646397203749602641303409310153641529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 921345310323064547654073189084362087 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (120 : Int) - 119 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1646397203749602641303409310153641529 : Int) - (Nat.log2 1004461575231435844064038685344140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G021082P07LogDown_exact : rdn (q11EdgeS001G021082P07LogArgument / pow2z q11EdgeS001G021082P07LogK) = q11EdgeS001G021082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogArgument = N3.frac (1646397203749602641303409310153641529) (1004461575231435844064038685344140625) := rfl
  have hInt10 : (1004461575231435844064038685344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2008923150462871688128077370688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1646397203749602641303409310153641529 : Int) * 1 * (2008923150462871688128077370688281250 : Int) = (1646397203749602641303409310153641529 : Int) * 1004461575231435844064038685344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P07LogArgument / pow2z q11EdgeS001G021082P07LogK) = N3.frac (1646397203749602641303409310153641529) (2008923150462871688128077370688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2008923150462871688128077370688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901096126570 : Int) * 2008923150462871688128077370688281250 ≤ (1646397203749602641303409310153641529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1685350081573048116943352939025697004 rfl
  have hInt18 : (1646397203749602641303409310153641529 : Int) * 1099511627776 < ((901096126570 : Int)+1) * 2008923150462871688128077370688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323573068889823571184724431662584245 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P07LogArgument / pow2z q11EdgeS001G021082P07LogK)) = N3.frac (901096126570) 1099511627776 := root129_rdn_cert (901096126570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P07LogDown = N3.frac (450548063285) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901096126570 : Int) * 549755813888 = (450548063285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P07LogArgument / pow2z q11EdgeS001G021082P07LogK)) = q11EdgeS001G021082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P07LogUp_exact : rup (q11EdgeS001G021082P07LogArgument / pow2z q11EdgeS001G021082P07LogK) = q11EdgeS001G021082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogArgument = N3.frac (1646397203749602641303409310153641529) (1004461575231435844064038685344140625) := rfl
  have hInt10 : (1004461575231435844064038685344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2008923150462871688128077370688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1646397203749602641303409310153641529 : Int) * 1 * (2008923150462871688128077370688281250 : Int) = (1646397203749602641303409310153641529 : Int) * 1004461575231435844064038685344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P07LogArgument / pow2z q11EdgeS001G021082P07LogK) = N3.frac (1646397203749602641303409310153641529) (2008923150462871688128077370688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2008923150462871688128077370688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901096126571 : Int)-1) * 2008923150462871688128077370688281250 < (1646397203749602641303409310153641529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1685350081573048116943352939025697003 rfl
  have hInt18 : (1646397203749602641303409310153641529 : Int) * 1099511627776 ≤ (901096126571 : Int) * 2008923150462871688128077370688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323573068889823571184724431662584246 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P07LogArgument / pow2z q11EdgeS001G021082P07LogK)) = N3.frac (901096126571) 1099511627776 := root129_rup_cert (901096126571 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P07LogUp = N3.frac (901096126571) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901096126571 : Int) * 1099511627776 = (901096126571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P07LogArgument / pow2z q11EdgeS001G021082P07LogK)) = q11EdgeS001G021082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P07LogY_exact : logCoordinate q11EdgeS001G021082P07LogDown = q11EdgeS001G021082P07LogY := by
  have hBridge1 : q11EdgeS001G021082P07LogDown = N3.frac (450548063285) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450548063285 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99207750603 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P07LogDown - (1 : Rat)) = N3.frac (-99207750603) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450548063285 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000303877173 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P07LogDown + (1 : Rat)) = N3.frac (1000303877173) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99207750603 : Int) * 549755813888 * (1000303877173 : Int) = (-99207750603 : Int) * 549755813888 * (1000303877173 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P07LogDown - (1 : Rat)) / (q11EdgeS001G021082P07LogDown + (1 : Rat))) = N3.frac (-99207750603) (1000303877173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P07LogDown = ((q11EdgeS001G021082P07LogDown - (1 : Rat)) / (q11EdgeS001G021082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P07LogDown = N3.frac (-99207750603) (1000303877173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt23 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99207750603 : Int) * 1000303877173 = (-99207750603 : Int) * 1000303877173 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P07LogDown = q11EdgeS001G021082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P07LogH0 : Rat := ((387445206931408048072647186011645791454788676859546538582792042354795066897851963242887212117586991350573479230578637867308 : Rat) / 386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865)
def q11EdgeS001G021082P07LogH1 : Rat := ((388230755367585323276473171202741637771795018658145820160679842851016722616743659164061119864750081 : Rat) / 1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555)
def q11EdgeS001G021082P07LogH2 : Rat := ((77686655713440441738920539405771408511729984040922219965606654024325751648 : Rat) / 385702489756961477408221570299198695059160071514483930498042355741943764265)
def q11EdgeS001G021082P07LogH3 : Rat := ((11098311253312936656336909214946380499061409897351 : Rat) / 77093636839624624189864101594241912776133027540157)
def q11EdgeS001G021082P07LogH4 : Rat := ((11095265913578062396963700 : Rat) / 99060176822046290776720971)
def q11EdgeS001G021082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P07LogP1 : Rat := ((9842177779707046863609 : Rat) / 1000607846687336270471929)
def q11EdgeS001G021082P07LogP2 : Rat := ((96868463447359134700948202356161323848504881 : Rat) / 1001216062852267846621611709016128737352376981041)
def q11EdgeS001G021082P07LogP3 : Rat := ((953396638495962355049418543523948007955268030135154008574977775529 : Rat) / 1001824648719380460800575507270645961192623562375282936358551573355698089)
def q11EdgeS001G021082P07LogP4 : Rat := ((9383499210652352775111829410089770103646386529591270791815430055867495697795659080824161 : Rat) / 1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681)
def q11EdgeS001G021082P07LogP5 : Rat := ((92354067426981200263843904892523660007965208986107163789731174847245504533435159568762844048590161869878857049 : Rat) / 1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649)
def q11EdgeS001G021082P07LogP6 : Rat := ((908965150295400728003334584127342905998756286929612312135622890477019305613615013698187006663736701286625241817936782816277111229841 : Rat) / 1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921)
theorem q11EdgeS001G021082P07LogH6_exact : hsum (q11EdgeS001G021082P07LogY ^ 2) 6 0 = q11EdgeS001G021082P07LogH6 := by
  have hBridge1 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt2 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge6 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge8 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P07LogH5_exact : hsum (q11EdgeS001G021082P07LogY ^ 2) 5 1 = q11EdgeS001G021082P07LogH5 := by
  have hBridge1 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt2 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge6 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge8 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9842177779707046863609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1000607846687336270471929 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH6)) = q11EdgeS001G021082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 5 0 q11EdgeS001G021082P07LogH6 q11EdgeS001G021082P07LogH5 q11EdgeS001G021082P07LogH6_exact hBridge32
theorem q11EdgeS001G021082P07LogH4_exact : hsum (q11EdgeS001G021082P07LogY ^ 2) 4 2 = q11EdgeS001G021082P07LogH4 := by
  have hBridge1 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt2 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge6 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge8 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogH4 = N3.frac (11095265913578062396963700) (99060176822046290776720971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11006686313560698975191219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9842177779707046863609 : Int) * (1 : Int) * (11006686313560698975191219 : Int) = (9842177779707046863609 : Int) * 1000607846687336270471929 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH5) = N3.frac (9842177779707046863609) (11006686313560698975191219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11006686313560698975191219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99060176822046290776720971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11006686313560698975191219 + (9842177779707046863609 : Int) * 9) * (99060176822046290776720971 : Int) = (11095265913578062396963700 : Int) * 9 * 11006686313560698975191219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH5)) = N3.frac (11095265913578062396963700) (99060176822046290776720971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99060176822046290776720971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99060176822046290776720971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11095265913578062396963700 : Int) * 99060176822046290776720971 = (11095265913578062396963700 : Int) * 99060176822046290776720971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH5)) = q11EdgeS001G021082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 4 1 q11EdgeS001G021082P07LogH5 q11EdgeS001G021082P07LogH4 q11EdgeS001G021082P07LogH5_exact hBridge32
theorem q11EdgeS001G021082P07LogH3_exact : hsum (q11EdgeS001G021082P07LogY ^ 2) 3 3 = q11EdgeS001G021082P07LogH3 := by
  have hBridge1 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt2 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge6 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge8 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogH3 = N3.frac (11098311253312936656336909214946380499061409897351) (77093636839624624189864101594241912776133027540157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P07LogH4 = N3.frac (11095265913578062396963700) (99060176822046290776720971) := rfl
  have hInt19 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99060176822046290776720971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11013376691374946312837728799177416110876146791451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9842177779707046863609 : Int) * (11095265913578062396963700 : Int) * (11013376691374946312837728799177416110876146791451 : Int) = (12133508848284334785597202252709198312180443700 : Int) * 1000607846687336270471929 * 99060176822046290776720971 := rfl
  have hBridge23 : ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH4) = N3.frac (12133508848284334785597202252709198312180443700) (11013376691374946312837728799177416110876146791451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11013376691374946312837728799177416110876146791451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77093636839624624189864101594241912776133027540157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11013376691374946312837728799177416110876146791451 + (12133508848284334785597202252709198312180443700 : Int) * 7) * (77093636839624624189864101594241912776133027540157 : Int) = (11098311253312936656336909214946380499061409897351 : Int) * 7 * 11013376691374946312837728799177416110876146791451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH4)) = N3.frac (11098311253312936656336909214946380499061409897351) (77093636839624624189864101594241912776133027540157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77093636839624624189864101594241912776133027540157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77093636839624624189864101594241912776133027540157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11098311253312936656336909214946380499061409897351 : Int) * 77093636839624624189864101594241912776133027540157 = (11098311253312936656336909214946380499061409897351 : Int) * 77093636839624624189864101594241912776133027540157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH4)) = q11EdgeS001G021082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 3 2 q11EdgeS001G021082P07LogH4 q11EdgeS001G021082P07LogH3 q11EdgeS001G021082P07LogH4_exact hBridge32
theorem q11EdgeS001G021082P07LogH2_exact : hsum (q11EdgeS001G021082P07LogY ^ 2) 2 4 = q11EdgeS001G021082P07LogH2 := by
  have hBridge1 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt2 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge6 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge8 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogH2 = N3.frac (77686655713440441738920539405771408511729984040922219965606654024325751648) (385702489756961477408221570299198695059160071514483930498042355741943764265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P07LogH3 = N3.frac (11098311253312936656336909214946380499061409897351) (77093636839624624189864101594241912776133027540157) := rfl
  have hInt19 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77093636839624624189864101594241912776133027540157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77140497951392295481644314059839739011832014302896786099608471148388752853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9842177779707046863609 : Int) * (11098311253312936656336909214946380499061409897351 : Int) * (77140497951392295481644314059839739011832014302896786099608471148388752853 : Int) = (109231552409629251455245069186333899979593947605086773199636575187399759 : Int) * 1000607846687336270471929 * 77093636839624624189864101594241912776133027540157 := rfl
  have hBridge23 : ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH3) = N3.frac (109231552409629251455245069186333899979593947605086773199636575187399759) (77140497951392295481644314059839739011832014302896786099608471148388752853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77140497951392295481644314059839739011832014302896786099608471148388752853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (385702489756961477408221570299198695059160071514483930498042355741943764265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77140497951392295481644314059839739011832014302896786099608471148388752853 + (109231552409629251455245069186333899979593947605086773199636575187399759 : Int) * 5) * (385702489756961477408221570299198695059160071514483930498042355741943764265 : Int) = (77686655713440441738920539405771408511729984040922219965606654024325751648 : Int) * 5 * 77140497951392295481644314059839739011832014302896786099608471148388752853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH3)) = N3.frac (77686655713440441738920539405771408511729984040922219965606654024325751648) (385702489756961477408221570299198695059160071514483930498042355741943764265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (385702489756961477408221570299198695059160071514483930498042355741943764265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (385702489756961477408221570299198695059160071514483930498042355741943764265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77686655713440441738920539405771408511729984040922219965606654024325751648 : Int) * 385702489756961477408221570299198695059160071514483930498042355741943764265 = (77686655713440441738920539405771408511729984040922219965606654024325751648 : Int) * 385702489756961477408221570299198695059160071514483930498042355741943764265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH3)) = q11EdgeS001G021082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 2 3 q11EdgeS001G021082P07LogH3 q11EdgeS001G021082P07LogH2 q11EdgeS001G021082P07LogH3_exact hBridge32
theorem q11EdgeS001G021082P07LogH1_exact : hsum (q11EdgeS001G021082P07LogY ^ 2) 1 5 = q11EdgeS001G021082P07LogH1 := by
  have hBridge1 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt2 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge6 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge8 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogH1 = N3.frac (388230755367585323276473171202741637771795018658145820160679842851016722616743659164061119864750081) (1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P07LogH2 = N3.frac (77686655713440441738920539405771408511729984040922219965606654024325751648) (385702489756961477408221570299198695059160071514483930498042355741943764265) := rfl
  have hInt19 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (385702489756961477408221570299198695059160071514483930498042355741943764265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (385936937737657598235705546851788136323935614227874777345532857948934643748024763572604170275817185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9842177779707046863609 : Int) * (77686655713440441738920539405771408511729984040922219965606654024325751648 : Int) * (385936937737657598235705546851788136323935614227874777345532857948934643748024763572604170275817185 : Int) = (764605876642575013589208116984500482619801476757014271715661634027359622906298530485649862977632 : Int) * 1000607846687336270471929 * 385702489756961477408221570299198695059160071514483930498042355741943764265 := rfl
  have hBridge23 : ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH2) = N3.frac (764605876642575013589208116984500482619801476757014271715661634027359622906298530485649862977632) (385936937737657598235705546851788136323935614227874777345532857948934643748024763572604170275817185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (385936937737657598235705546851788136323935614227874777345532857948934643748024763572604170275817185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 385936937737657598235705546851788136323935614227874777345532857948934643748024763572604170275817185 + (764605876642575013589208116984500482619801476757014271715661634027359622906298530485649862977632 : Int) * 3) * (1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555 : Int) = (388230755367585323276473171202741637771795018658145820160679842851016722616743659164061119864750081 : Int) * 3 * 385936937737657598235705546851788136323935614227874777345532857948934643748024763572604170275817185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH2)) = N3.frac (388230755367585323276473171202741637771795018658145820160679842851016722616743659164061119864750081) (1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (388230755367585323276473171202741637771795018658145820160679842851016722616743659164061119864750081 : Int) * 1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555 = (388230755367585323276473171202741637771795018658145820160679842851016722616743659164061119864750081 : Int) * 1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH2)) = q11EdgeS001G021082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 1 4 q11EdgeS001G021082P07LogH2 q11EdgeS001G021082P07LogH1 q11EdgeS001G021082P07LogH2_exact hBridge32
theorem q11EdgeS001G021082P07LogH0_exact : hsum (q11EdgeS001G021082P07LogY ^ 2) 0 6 = q11EdgeS001G021082P07LogH0 := by
  have hBridge1 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt2 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge6 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge8 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P07LogH0 = N3.frac (387445206931408048072647186011645791454788676859546538582792042354795066897851963242887212117586991350573479230578637867308) (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P07LogH1 = N3.frac (388230755367585323276473171202741637771795018658145820160679842851016722616743659164061119864750081) (1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555) := rfl
  have hInt19 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9842177779707046863609 : Int) * (388230755367585323276473171202741637771795018658145820160679842851016722616743659164061119864750081 : Int) * (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 : Int) = (1273678704625910194525813287942539050144520192942864274583821665581823479402973183315550336297128746059400616682559567443 : Int) * 1000607846687336270471929 * 1157810813212972794707116640555364408971806842683624332036598573846803931244074290717812510827451555 := rfl
  have hBridge23 : ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH1) = N3.frac (1273678704625910194525813287942539050144520192942864274583821665581823479402973183315550336297128746059400616682559567443) (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 + (1273678704625910194525813287942539050144520192942864274583821665581823479402973183315550336297128746059400616682559567443 : Int) * 1) * (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 : Int) = (387445206931408048072647186011645791454788676859546538582792042354795066897851963242887212117586991350573479230578637867308 : Int) * 1 * 386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH1)) = N3.frac (387445206931408048072647186011645791454788676859546538582792042354795066897851963242887212117586991350573479230578637867308) (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (387445206931408048072647186011645791454788676859546538582792042354795066897851963242887212117586991350573479230578637867308 : Int) * 386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 = (387445206931408048072647186011645791454788676859546538582792042354795066897851963242887212117586991350573479230578637867308 : Int) * 386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P07LogY ^ 2) * q11EdgeS001G021082P07LogH1)) = q11EdgeS001G021082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 0 5 q11EdgeS001G021082P07LogH1 q11EdgeS001G021082P07LogH0 q11EdgeS001G021082P07LogH1_exact hBridge32
theorem q11EdgeS001G021082P07LogP0_exact : (q11EdgeS001G021082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P07LogP0 := by
  have hBridge1 : q11EdgeS001G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P07LogP1_exact : (q11EdgeS001G021082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P07LogP1 := by
  have hBridge1 : q11EdgeS001G021082P07LogP1 = N3.frac (9842177779707046863609) (1000607846687336270471929) := rfl
  have hBridge2 : q11EdgeS001G021082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt4 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge8 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge10 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9842177779707046863609 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1 * 1000607846687336270471929 := rfl
  have hBridge15 : (q11EdgeS001G021082P07LogP0 * (q11EdgeS001G021082P07LogY ^ 2)) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9842177779707046863609 : Int) * 1000607846687336270471929 = (9842177779707046863609 : Int) * 1000607846687336270471929 := rfl
  have hBridge19 : (q11EdgeS001G021082P07LogP0 * (q11EdgeS001G021082P07LogY ^ 2)) = q11EdgeS001G021082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 0 q11EdgeS001G021082P07LogP0 q11EdgeS001G021082P07LogP1 q11EdgeS001G021082P07LogP0_exact hBridge19
theorem q11EdgeS001G021082P07LogP2_exact : (q11EdgeS001G021082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P07LogP2 := by
  have hBridge1 : q11EdgeS001G021082P07LogP2 = N3.frac (96868463447359134700948202356161323848504881) (1001216062852267846621611709016128737352376981041) := rfl
  have hBridge2 : q11EdgeS001G021082P07LogP1 = N3.frac (9842177779707046863609) (1000607846687336270471929) := rfl
  have hBridge3 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt4 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge8 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge10 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge9.trans hBridge8
  have hInt11 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001216062852267846621611709016128737352376981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9842177779707046863609 : Int) * (9842177779707046863609 : Int) * (1001216062852267846621611709016128737352376981041 : Int) = (96868463447359134700948202356161323848504881 : Int) * 1000607846687336270471929 * 1000607846687336270471929 := rfl
  have hBridge15 : (q11EdgeS001G021082P07LogP1 * (q11EdgeS001G021082P07LogY ^ 2)) = N3.frac (96868463447359134700948202356161323848504881) (1001216062852267846621611709016128737352376981041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001216062852267846621611709016128737352376981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001216062852267846621611709016128737352376981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96868463447359134700948202356161323848504881 : Int) * 1001216062852267846621611709016128737352376981041 = (96868463447359134700948202356161323848504881 : Int) * 1001216062852267846621611709016128737352376981041 := rfl
  have hBridge19 : (q11EdgeS001G021082P07LogP1 * (q11EdgeS001G021082P07LogY ^ 2)) = q11EdgeS001G021082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 1 q11EdgeS001G021082P07LogP1 q11EdgeS001G021082P07LogP2 q11EdgeS001G021082P07LogP1_exact hBridge19
theorem q11EdgeS001G021082P07LogP3_exact : (q11EdgeS001G021082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P07LogP3 := by
  have hBridge1 : q11EdgeS001G021082P07LogP3 = N3.frac (953396638495962355049418543523948007955268030135154008574977775529) (1001824648719380460800575507270645961192623562375282936358551573355698089) := rfl
  have hBridge2 : q11EdgeS001G021082P07LogP2 = N3.frac (96868463447359134700948202356161323848504881) (1001216062852267846621611709016128737352376981041) := rfl
  have hBridge3 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt4 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge8 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge10 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge9.trans hBridge8
  have hInt11 : (1001216062852267846621611709016128737352376981041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001824648719380460800575507270645961192623562375282936358551573355698089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96868463447359134700948202356161323848504881 : Int) * (9842177779707046863609 : Int) * (1001824648719380460800575507270645961192623562375282936358551573355698089 : Int) = (953396638495962355049418543523948007955268030135154008574977775529 : Int) * 1001216062852267846621611709016128737352376981041 * 1000607846687336270471929 := rfl
  have hBridge15 : (q11EdgeS001G021082P07LogP2 * (q11EdgeS001G021082P07LogY ^ 2)) = N3.frac (953396638495962355049418543523948007955268030135154008574977775529) (1001824648719380460800575507270645961192623562375282936358551573355698089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001824648719380460800575507270645961192623562375282936358551573355698089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001824648719380460800575507270645961192623562375282936358551573355698089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (953396638495962355049418543523948007955268030135154008574977775529 : Int) * 1001824648719380460800575507270645961192623562375282936358551573355698089 = (953396638495962355049418543523948007955268030135154008574977775529 : Int) * 1001824648719380460800575507270645961192623562375282936358551573355698089 := rfl
  have hBridge19 : (q11EdgeS001G021082P07LogP2 * (q11EdgeS001G021082P07LogY ^ 2)) = q11EdgeS001G021082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 2 q11EdgeS001G021082P07LogP2 q11EdgeS001G021082P07LogP3 q11EdgeS001G021082P07LogP2_exact hBridge19
theorem q11EdgeS001G021082P07LogP4_exact : (q11EdgeS001G021082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P07LogP4 := by
  have hBridge1 : q11EdgeS001G021082P07LogP4 = N3.frac (9383499210652352775111829410089770103646386529591270791815430055867495697795659080824161) (1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681) := rfl
  have hBridge2 : q11EdgeS001G021082P07LogP3 = N3.frac (953396638495962355049418543523948007955268030135154008574977775529) (1001824648719380460800575507270645961192623562375282936358551573355698089) := rfl
  have hBridge3 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt4 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge8 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge10 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge9.trans hBridge8
  have hInt11 : (1001824648719380460800575507270645961192623562375282936358551573355698089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (953396638495962355049418543523948007955268030135154008574977775529 : Int) * (9842177779707046863609 : Int) * (1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681 : Int) = (9383499210652352775111829410089770103646386529591270791815430055867495697795659080824161 : Int) * 1001824648719380460800575507270645961192623562375282936358551573355698089 * 1000607846687336270471929 := rfl
  have hBridge15 : (q11EdgeS001G021082P07LogP3 * (q11EdgeS001G021082P07LogY ^ 2)) = N3.frac (9383499210652352775111829410089770103646386529591270791815430055867495697795659080824161) (1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9383499210652352775111829410089770103646386529591270791815430055867495697795659080824161 : Int) * 1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681 = (9383499210652352775111829410089770103646386529591270791815430055867495697795659080824161 : Int) * 1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681 := rfl
  have hBridge19 : (q11EdgeS001G021082P07LogP3 * (q11EdgeS001G021082P07LogY ^ 2)) = q11EdgeS001G021082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 3 q11EdgeS001G021082P07LogP3 q11EdgeS001G021082P07LogP4 q11EdgeS001G021082P07LogP3_exact hBridge19
theorem q11EdgeS001G021082P07LogP5_exact : (q11EdgeS001G021082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P07LogP5 := by
  have hBridge1 : q11EdgeS001G021082P07LogP5 = N3.frac (92354067426981200263843904892523660007965208986107163789731174847245504533435159568762844048590161869878857049) (1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649) := rfl
  have hBridge2 : q11EdgeS001G021082P07LogP4 = N3.frac (9383499210652352775111829410089770103646386529591270791815430055867495697795659080824161) (1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681) := rfl
  have hBridge3 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt4 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge8 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge10 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge9.trans hBridge8
  have hInt11 : (1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9383499210652352775111829410089770103646386529591270791815430055867495697795659080824161 : Int) * (9842177779707046863609 : Int) * (1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649 : Int) = (92354067426981200263843904892523660007965208986107163789731174847245504533435159568762844048590161869878857049 : Int) * 1002433604513396359053780641173475678763469127864609811287098332334895178566298087201569273443681 * 1000607846687336270471929 := rfl
  have hBridge15 : (q11EdgeS001G021082P07LogP4 * (q11EdgeS001G021082P07LogY ^ 2)) = N3.frac (92354067426981200263843904892523660007965208986107163789731174847245504533435159568762844048590161869878857049) (1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92354067426981200263843904892523660007965208986107163789731174847245504533435159568762844048590161869878857049 : Int) * 1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649 = (92354067426981200263843904892523660007965208986107163789731174847245504533435159568762844048590161869878857049 : Int) * 1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649 := rfl
  have hBridge19 : (q11EdgeS001G021082P07LogP4 * (q11EdgeS001G021082P07LogY ^ 2)) = q11EdgeS001G021082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 4 q11EdgeS001G021082P07LogP4 q11EdgeS001G021082P07LogP5 q11EdgeS001G021082P07LogP4_exact hBridge19
theorem q11EdgeS001G021082P07LogP6_exact : (q11EdgeS001G021082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P07LogP6 := by
  have hBridge1 : q11EdgeS001G021082P07LogP6 = N3.frac (908965150295400728003334584127342905998756286929612312135622890477019305613615013698187006663736701286625241817936782816277111229841) (1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921) := rfl
  have hBridge2 : q11EdgeS001G021082P07LogP5 = N3.frac (92354067426981200263843904892523660007965208986107163789731174847245504533435159568762844048590161869878857049) (1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649) := rfl
  have hBridge3 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hInt4 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge8 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge10 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge9.trans hBridge8
  have hInt11 : (1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92354067426981200263843904892523660007965208986107163789731174847245504533435159568762844048590161869878857049 : Int) * (9842177779707046863609 : Int) * (1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921 : Int) = (908965150295400728003334584127342905998756286929612312135622890477019305613615013698187006663736701286625241817936782816277111229841 : Int) * 1003042930459174384099016552529099356895179627705464089112229144647307125762205168985900420211142500271465139256872930649 * 1000607846687336270471929 := rfl
  have hBridge15 : (q11EdgeS001G021082P07LogP5 * (q11EdgeS001G021082P07LogY ^ 2)) = N3.frac (908965150295400728003334584127342905998756286929612312135622890477019305613615013698187006663736701286625241817936782816277111229841) (1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (908965150295400728003334584127342905998756286929612312135622890477019305613615013698187006663736701286625241817936782816277111229841 : Int) * 1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921 = (908965150295400728003334584127342905998756286929612312135622890477019305613615013698187006663736701286625241817936782816277111229841 : Int) * 1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921 := rfl
  have hBridge19 : (q11EdgeS001G021082P07LogP5 * (q11EdgeS001G021082P07LogY ^ 2)) = q11EdgeS001G021082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07LogY ^ 2) 5 q11EdgeS001G021082P07LogP5 q11EdgeS001G021082P07LogP6 q11EdgeS001G021082P07LogP5_exact hBridge19
def q11EdgeS001G021082P07LogPositive : QI := ⟨((67913773277 : Rat) / 137438953472), ((271655093109 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082P07LogPositive_exact : logPos q11EdgeS001G021082P07LogArgument q11EdgeS001G021082P07LogK = q11EdgeS001G021082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P07LogArgument q11EdgeS001G021082P07LogK q11EdgeS001G021082P07LogDown q11EdgeS001G021082P07LogUp q11EdgeS001G021082P07LogY q11EdgeS001G021082P07LogH0 q11EdgeS001G021082P07LogP6 q11EdgeS001G021082P07LogPositive
    q11EdgeS001G021082P07LogDown_exact q11EdgeS001G021082P07LogUp_exact q11EdgeS001G021082P07LogY_exact q11EdgeS001G021082P07LogH0_exact q11EdgeS001G021082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P07LogDown = N3.frac (450548063285) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G021082P07LogUp = N3.frac (901096126571) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P07LogY = N3.frac (-99207750603) (1000303877173) := rfl
  have hBridge7 : q11EdgeS001G021082P07LogH0 = N3.frac (387445206931408048072647186011645791454788676859546538582792042354795066897851963242887212117586991350573479230578637867308) (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865) := rfl
  have hBridge8 : q11EdgeS001G021082P07LogP6 = N3.frac (908965150295400728003334584127342905998756286929612312135622890477019305613615013698187006663736701286625241817936782816277111229841) (1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450548063285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450548063284 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000303877173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000303877172 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99207750603 : Int) * 1 < (0 : Int) * 1000303877173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99207750602 rfl
  have hBridge16 : q11EdgeS001G021082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G021082P07LogY) = N3.frac (99207750603) (1000303877173) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99207750603) (1000303877173))
  have hInt18 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99207750603 : Int) * (387445206931408048072647186011645791454788676859546538582792042354795066897851963242887212117586991350573479230578637867308 : Int) * (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 : Int) = (-38437567461578856560818216855853105932221223603950250259393550005347521837976798445814277653419529748064811868533245836919343870986724 : Int) * 1000303877173 * 386171528226782137878121372723703252404644156666603674308208220689213243418448990059571661781289862604514078613896078299865 := rfl
  have hBridge22 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0) = N3.frac (-38437567461578856560818216855853105932221223603950250259393550005347521837976798445814277653419529748064811868533245836919343870986724) (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38437567461578856560818216855853105932221223603950250259393550005347521837976798445814277653419529748064811868533245836919343870986724 : Int) * (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 : Int) = (-76875134923157713121636433711706211864442447207900500518787100010695043675953596891628555306839059496129623737066491673838687741973448 : Int) * 1 * 386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) = N3.frac (-76875134923157713121636433711706211864442447207900500518787100010695043675953596891628555306839059496129623737066491673838687741973448) (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1003957613904610508497376069171902036025252014121160462725062756168345174223183947349248239142918641003114191885930803894325237166962117364190532380655299333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99207750603 : Int) * (908965150295400728003334584127342905998756286929612312135622890477019305613615013698187006663736701286625241817936782816277111229841 : Int) * (1003957613904610508497376069171902036025252014121160462725062756168345174223183947349248239142918641003114191885930803894325237166962117364190532380655299333 : Int) = (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123 : Int) * 1000303877173 * 1003652626781710058356736958919321015619945936107683221324187228836723566587186955719121836217286363009391446240796769094865155774609124518251921 := rfl
  have hBridge32 : ((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) = N3.frac (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123) (1003957613904610508497376069171902036025252014121160462725062756168345174223183947349248239142918641003114191885930803894325237166962117364190532380655299333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000303877173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99207750603 : Int) * (-99207750603 : Int) * (1000607846687336270471929 : Int) = (9842177779707046863609 : Int) * 1000303877173 * 1000303877173 := rfl
  have hBridge37 : (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) = N3.frac (9842177779707046863609) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G021082P07LogY ^ 2) = (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogY) := pow_two q11EdgeS001G021082P07LogY
  have hBridge39 : (q11EdgeS001G021082P07LogY ^ 2) = N3.frac (9842177779707046863609) (1000607846687336270471929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1000607846687336270471929 - (9842177779707046863609 : Int) * 1) * (1000607846687336270471929 : Int) = (990765668907629223608320 : Int) * 1 * 1000607846687336270471929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2)) = N3.frac (990765668907629223608320) (1000607846687336270471929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1003957613904610508497376069171902036025252014121160462725062756168345174223183947349248239142918641003114191885930803894325237166962117364190532380655299333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1000607846687336270471929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (994082487148356659115298250691977206358781905187046046632128485314030230668892743051416425017725690987708466316166317839906468198498457779297024440155504640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (990765668907629223608320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123 : Int) * 1000607846687336270471929 * (994082487148356659115298250691977206358781905187046046632128485314030230668892743051416425017725690987708466316166317839906468198498457779297024440155504640 : Int) = (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123 : Int) * 1003957613904610508497376069171902036025252014121160462725062756168345174223183947349248239142918641003114191885930803894325237166962117364190532380655299333 * (990765668907629223608320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))) = N3.frac (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123) (994082487148356659115298250691977206358781905187046046632128485314030230668892743051416425017725690987708466316166317839906468198498457779297024440155504640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (994082487148356659115298250691977206358781905187046046632128485314030230668892743051416425017725690987708466316166317839906468198498457779297024440155504640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123 : Int) * (497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320 : Int) = (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123 : Int) * 1 * 994082487148356659115298250691977206358781905187046046632128485314030230668892743051416425017725690987708466316166317839906468198498457779297024440155504640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2)))) = N3.frac (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123) (497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G021082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G021082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G021082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G021082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901096126571 : Int) * 549755813888 - (450548063285 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G021082P07LogUp - q11EdgeS001G021082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901096126570 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450548063285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (901096126570 : Int) = (1 : Int) * 1099511627776 * (450548063285 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G021082P07LogUp - q11EdgeS001G021082P07LogDown) / q11EdgeS001G021082P07LogDown) = N3.frac (1) (901096126570) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76875134923157713121636433711706211864442447207900500518787100010695043675953596891628555306839059496129623737066491673838687741973448 : Int) * 497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320 - (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123 : Int) * 386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645) * (38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640 : Int) = (-7616524447457603515411270832896471386281697911099944389541658421546287543345783044993000655845885281630712533632645965427035923169907683822706668660348686207 : Int) * 386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 * 497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) = N3.frac (-7616524447457603515411270832896471386281697911099944389541658421546287543345783044993000655845885281630712533632645965427035923169907683822706668660348686207) (38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G021082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7616524447457603515411270832896471386281697911099944389541658421546287543345783044993000655845885281630712533632645965427035923169907683822706668660348686207 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640) * (3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 : Int) = (1803562762371263855557650892239183025184687970447168669971594016322269929162068418496985221860326882529323841587610759195713292694528028602145736724892743396945306505371313 : Int) * 38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) + ((q11EdgeS001G021082P07LogK : Rat) * L2.lo)) = N3.frac (1803562762371263855557650892239183025184687970447168669971594016322269929162068418496985221860326882529323841587610759195713292694528028602145736724892743396945306505371313) (3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7654435151042346275187796530328224488962620669940254559067389336918032776150474121495906472636487820605355190634480647367279805128438124900587088189197385728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76875134923157713121636433711706211864442447207900500518787100010695043675953596891628555306839059496129623737066491673838687741973448 : Int) * 497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320 + (90176387937324527201699455574470157411385886341891286877829066030502114974131756160226165270351089745301426209798438681657395619827356539344123 : Int) * 386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645) * (7654435151042346275187796530328224488962620669940254559067389336918032776150474121495906472636487820605355190634480647367279805128438124900587088189197385728 : Int) = (-1523304889488743270333784571141481934024645901371718192609001432673420373435417143857396873079442090435815693162373909158145392722586488979450651150657938253 : Int) * 386288876939072782137066672464997410659075785385002490936268411734011641650453149194715669519462873112255896769143968798654549622481645 * 497041243574178329557649125345988603179390952593523023316064242657015115334446371525708212508862845493854233158083158919953234099249228889648512220077752320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) = N3.frac (-1523304889488743270333784571141481934024645901371718192609001432673420373435417143857396873079442090435815693162373909158145392722586488979450651150657938253) (7654435151042346275187796530328224488962620669940254559067389336918032776150474121495906472636487820605355190634480647367279805128438124900587088189197385728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7654435151042346275187796530328224488962620669940254559067389336918032776150474121495906472636487820605355190634480647367279805128438124900587088189197385728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901096126570 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1523304889488743270333784571141481934024645901371718192609001432673420373435417143857396873079442090435815693162373909158145392722586488979450651150657938253 : Int) * 901096126570 + (1 : Int) * 7654435151042346275187796530328224488962620669940254559067389336918032776150474121495906472636487820605355190634480647367279805128438124900587088189197385728) * (38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640 : Int) = (-7616524447401243440481418569401043350824446592720852408067366191400386750410994387401621991269299731241994636678984123367517353170542282991840959775426474113 : Int) * 7654435151042346275187796530328224488962620669940254559067389336918032776150474121495906472636487820605355190634480647367279805128438124900587088189197385728 * 901096126570 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) + ((q11EdgeS001G021082P07LogUp - q11EdgeS001G021082P07LogDown) / q11EdgeS001G021082P07LogDown)) = N3.frac (-7616524447401243440481418569401043350824446592720852408067366191400386750410994387401621991269299731241994636678984123367517353170542282991840959775426474113) (38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G021082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7616524447401243440481418569401043350824446592720852408067366191400386750410994387401621991269299731241994636678984123367517353170542282991840959775426474113 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640) * (3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 : Int) = (1803562762376638771154433999925286823748949435618098874736828518494320602239663710042468699305675423884094256828551261473330303378783419157308367560479711124463668115874127 : Int) * 38272175755211731375938982651641122444813103349701272795336946684590163880752370607479532363182439103026775953172403236836399025642190624502935440945986928640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) + ((q11EdgeS001G021082P07LogUp - q11EdgeS001G021082P07LogDown) / q11EdgeS001G021082P07LogDown)) + ((q11EdgeS001G021082P07LogK : Rat) * L2.hi)) = N3.frac (1803562762376638771154433999925286823748949435618098874736828518494320602239663710042468699305675423884094256828551261473330303378783419157308367560479711124463668115874127) (3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543310186216 : Int) * 3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 ≤ (1803562762371263855557650892239183025184687970447168669971594016322269929162068418496985221860326882529323841587610759195713292694528028602145736724892743396945306505371313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383490051894978331498040577682479646884730199907636397286657866493949393144681985907307811080994935467165942064015878959957525570094709974289378123785661764054443924389888 rfl
  have hInt115 : (1803562762371263855557650892239183025184687970447168669971594016322269929162068418496985221860326882529323841587610759195713292694528028602145736724892743396945306505371313 : Int) * 1099511627776 < ((543310186216 : Int)+1) * 3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3266429053178161944069870823269012895841128807899262940037193402712113293847235682194911995893648686266192055179140862834285240394622260898869595660278338235945556075610111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) + ((q11EdgeS001G021082P07LogK : Rat) * L2.lo))) = N3.frac (543310186216) 1099511627776 := root129_rdn_cert (543310186216 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543310186218 : Int)-1) * 3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 < (1803562762376638771154433999925286823748949435618098874736828518494320602239663710042468699305675423884094256828551261473330303378783419157308367560479711124463668115874127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2643353143799443257098013591418922413519070709608716477511249764791105269080593344653244788757222878067738841250574004918542803414858289543928318835415065056592362892951551 rfl
  have hInt119 : (1803562762376638771154433999925286823748949435618098874736828518494320602239663710042468699305675423884094256828551261473330303378783419157308367560479711124463668115874127 : Int) * 1099511627776 ≤ (543310186218 : Int) * 3649919105073140275567911400951492542725859007806899337323851269206062686991917668102219806974643621733357997243156741794242765964716970873158973784064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006565961273697018469897809532570129206788298198182859812601504414957417911324323448975018217420743665619155992582736875699962549858681329230654948648934943407637107048448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) + ((q11EdgeS001G021082P07LogUp - q11EdgeS001G021082P07LogDown) / q11EdgeS001G021082P07LogDown)) + ((q11EdgeS001G021082P07LogK : Rat) * L2.hi))) = N3.frac (543310186218) 1099511627776 := root129_rup_cert (543310186218 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G021082P07LogPositive.lo = N3.frac (67913773277) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G021082P07LogPositive.hi = N3.frac (271655093109) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543310186216 : Int) * 137438953472 = (67913773277 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) + ((q11EdgeS001G021082P07LogK : Rat) * L2.lo))) = q11EdgeS001G021082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543310186218 : Int) * 549755813888 = (271655093109 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G021082P07LogY * q11EdgeS001G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G021082P07LogY) * q11EdgeS001G021082P07LogP6) / ((1 : Rat) - (q11EdgeS001G021082P07LogY ^ 2))))) + ((q11EdgeS001G021082P07LogUp - q11EdgeS001G021082P07LogDown) / q11EdgeS001G021082P07LogDown)) + ((q11EdgeS001G021082P07LogK : Rat) * L2.hi))) = q11EdgeS001G021082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G021082P07LogValue : QI := ⟨((67913773277 : Rat) / 137438953472), ((271655093109 : Rat) / 549755813888)⟩
theorem q11EdgeS001G021082P07LogValue_exact : logI q11EdgeS001G021082P07LogArgument = q11EdgeS001G021082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P07LogArgument q11EdgeS001G021082P07LogK q11EdgeS001G021082P07LogPositive q11EdgeS001G021082P07LogValue q11EdgeS001G021082P07LogK_exact q11EdgeS001G021082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P07LogArgument = N3.frac (1646397203749602641303409310153641529) (1004461575231435844064038685344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1004461575231435844064038685344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004461575231435844064038685344140624 rfl
  have hInt7 : (0 : Int) * 1004461575231435844064038685344140625 < (1646397203749602641303409310153641529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646397203749602641303409310153641528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P07LogPositive.lo = N3.frac (67913773277) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G021082P07LogPositive.hi = N3.frac (271655093109) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G021082P07LogValue.lo = N3.frac (67913773277) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G021082P07LogValue.hi = N3.frac (271655093109) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (67913773277 : Int) * 137438953472 = (67913773277 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G021082P07LogPositive.lo = q11EdgeS001G021082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271655093109 : Int) * 549755813888 = (271655093109 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G021082P07LogPositive.hi = q11EdgeS001G021082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P07AtanMagnitude : Rat := ((1278558465535085227 : Rat) / 108099278250000000)
def q11EdgeS001G021082P07AtanReduced : Rat := ((108099278250000000 : Rat) / 1278558465535085227)
def q11EdgeS001G021082P07AtanRatio : Rat := ((108099278250000000 : Rat) / 1278558465535085227)
def q11EdgeS001G021082P07AtanDown : Rat := ((92961265827 : Rat) / 1099511627776)
def q11EdgeS001G021082P07AtanUp : Rat := ((23240316457 : Rat) / 274877906944)
def q11EdgeS001G021082P07AtanIndex : Nat := 0
theorem q11EdgeS001G021082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P07AtanArgument = q11EdgeS001G021082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P07AtanArgument = N3.frac (1278558465535085227) (108099278250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (108099278250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108099278249999999 rfl
  have hInt5 : (0 : Int) * 108099278250000000 ≤ (1278558465535085227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1278558465535085227 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P07AtanMagnitude = N3.frac (1278558465535085227) (108099278250000000) := rfl
  have hInt8 : (108099278250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108099278250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1278558465535085227 : Int) * 108099278250000000 = (1278558465535085227 : Int) * 108099278250000000 := rfl
  have hBridge11 : q11EdgeS001G021082P07AtanArgument = q11EdgeS001G021082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P07AtanMagnitude = q11EdgeS001G021082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P07AtanMagnitude = N3.frac (1278558465535085227) (108099278250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (108099278250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108099278249999999 rfl
  have hInt5 : (1 : Int) * 108099278250000000 < (1278558465535085227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170459187285085226 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (108099278250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 108099278250000000 * (1278558465535085227 : Int) = (108099278250000000 : Int) * 1 * (1278558465535085227 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P07AtanMagnitude) = N3.frac (108099278250000000) (1278558465535085227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P07AtanReduced = N3.frac (108099278250000000) (1278558465535085227) := rfl
  have hInt14 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (108099278250000000 : Int) * 1278558465535085227 = (108099278250000000 : Int) * 1278558465535085227 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P07AtanMagnitude) = q11EdgeS001G021082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P07AtanIndex_exact : atIdx q11EdgeS001G021082P07AtanReduced = q11EdgeS001G021082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P07AtanReduced = N3.frac (108099278250000000) (1278558465535085227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1278558465535085227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278558465535085226 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (108099278250000000 : Int) * 8 < (1 : Int) * 1278558465535085227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413764239535085226 rfl
  have hBridge13 : q11EdgeS001G021082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P07AtanIndex]
theorem q11EdgeS001G021082P07AtanRatio_exact : (q11EdgeS001G021082P07AtanReduced - (q11EdgeS001G021082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P07AtanReduced * ((q11EdgeS001G021082P07AtanIndex : Rat) / 4)) = q11EdgeS001G021082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P07AtanReduced = N3.frac (108099278250000000) (1278558465535085227) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((108099278250000000 : Int) * 1 - (0 : Int) * 1278558465535085227) * (1278558465535085227 : Int) = (108099278250000000 : Int) * 1278558465535085227 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P07AtanReduced - ((q11EdgeS001G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (108099278250000000) (1278558465535085227) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108099278250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1278558465535085227 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P07AtanReduced * ((q11EdgeS001G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P07AtanReduced * ((q11EdgeS001G021082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (108099278250000000 : Int) * 1 * (1278558465535085227 : Int) = (108099278250000000 : Int) * 1278558465535085227 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P07AtanReduced - ((q11EdgeS001G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P07AtanReduced * ((q11EdgeS001G021082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (108099278250000000) (1278558465535085227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P07AtanRatio = N3.frac (108099278250000000) (1278558465535085227) := rfl
  have hInt35 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1278558465535085227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (108099278250000000 : Int) * 1278558465535085227 = (108099278250000000 : Int) * 1278558465535085227 := rfl
  have hBridge38 : ((q11EdgeS001G021082P07AtanReduced - ((q11EdgeS001G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P07AtanReduced * ((q11EdgeS001G021082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P07AtanDown_exact : rdn q11EdgeS001G021082P07AtanRatio = q11EdgeS001G021082P07AtanDown := by
  have hBridge1 : q11EdgeS001G021082P07AtanRatio = N3.frac (108099278250000000) (1278558465535085227) := rfl
  have hInt2 : 0 < (1278558465535085227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92961265827 : Int) * 1278558465535085227 ≤ (108099278250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99977089752362271 rfl
  have hInt4 : (108099278250000000 : Int) * 1099511627776 < ((92961265827 : Int)+1) * 1278558465535085227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1178581375782722955 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P07AtanRatio) = N3.frac (92961265827) 1099511627776 := root129_rdn_cert (92961265827 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92961265827 : Int) * 1099511627776 = (92961265827 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P07AtanRatio) = q11EdgeS001G021082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P07AtanUp_exact : rup q11EdgeS001G021082P07AtanRatio = q11EdgeS001G021082P07AtanUp := by
  have hBridge1 : q11EdgeS001G021082P07AtanRatio = N3.frac (108099278250000000) (1278558465535085227) := rfl
  have hInt2 : 0 < (1278558465535085227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92961265828 : Int)-1) * 1278558465535085227 < (108099278250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99977089752362270 rfl
  have hInt4 : (108099278250000000 : Int) * 1099511627776 ≤ (92961265828 : Int) * 1278558465535085227 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1178581375782722956 rfl
  have hBridge5 : (rup q11EdgeS001G021082P07AtanRatio) = N3.frac (92961265828) 1099511627776 := root129_rup_cert (92961265828 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P07AtanUp = N3.frac (23240316457) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92961265828 : Int) * 274877906944 = (23240316457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P07AtanRatio) = q11EdgeS001G021082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P07AtanH0 : Rat := ((991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G021082P07AtanH1 : Rat := ((818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G021082P07AtanH2 : Rat := ((135356413500720565368351438825759813003011006226304005886246367952785515157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G021082P07AtanH3 : Rat := ((15987658392784035071568430383235963736385481302711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G021082P07AtanH4 : Rat := ((13220407843263497499822575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G021082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P07AtanP1 : Rat := ((8641796944158157993929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G021082P07AtanP2 : Rat := ((74680654424061277673234619456995645600857041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G021082P07AtanP3 : Rat := ((645375051189584171954308795564235333764665563288202487447674904089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G021082P07AtanP4 : Rat := ((5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G021082P07AtanP5 : Rat := ((48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G021082P07AtanP6 : Rat := ((416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G021082P07AtanH6_exact : hsum (-q11EdgeS001G021082P07AtanDown ^ 2) 6 0 = q11EdgeS001G021082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge8 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (-8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P07AtanH5_exact : hsum (-q11EdgeS001G021082P07AtanDown ^ 2) 5 1 = q11EdgeS001G021082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge8 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (-8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8641796944158157993929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH6)) = q11EdgeS001G021082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P07AtanDown ^ 2) 5 0 q11EdgeS001G021082P07AtanH6 q11EdgeS001G021082P07AtanH5 q11EdgeS001G021082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58679f0a202fcb2f : q11EdgeS001G021082P07AtanH4 = N3.frac (13220407843263497499822575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanH4_exact : hsum (-q11EdgeS001G021082P07AtanDown ^ 2) 4 2 = q11EdgeS001G021082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge8 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (-8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P07AtanH4 = N3.frac (13220407843263497499822575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58679f0a202fcb2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8641796944158157993929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8641796944158157993929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH5) = N3.frac (-8641796944158157993929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8641796944158157993929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220407843263497499822575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH5)) = N3.frac (13220407843263497499822575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220407843263497499822575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220407843263497499822575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH5)) = q11EdgeS001G021082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P07AtanDown ^ 2) 4 1 q11EdgeS001G021082P07AtanH5 q11EdgeS001G021082P07AtanH4 q11EdgeS001G021082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0dc59c19e6b66fc8 : q11EdgeS001G021082P07AtanH3 = N3.frac (15987658392784035071568430383235963736385481302711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanH3_exact : hsum (-q11EdgeS001G021082P07AtanDown ^ 2) 3 3 = q11EdgeS001G021082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge8 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (-8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P07AtanH3 = N3.frac (15987658392784035071568430383235963736385481302711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dc59c19e6b66fc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P07AtanH4 = N3.frac (13220407843263497499822575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58679f0a202fcb2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8641796944158157993929 : Int) * (13220407843263497499822575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12694231122271004096014682377592782832825238575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH4) = N3.frac (-12694231122271004096014682377592782832825238575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12694231122271004096014682377592782832825238575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15987658392784035071568430383235963736385481302711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH4)) = N3.frac (15987658392784035071568430383235963736385481302711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15987658392784035071568430383235963736385481302711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15987658392784035071568430383235963736385481302711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH4)) = q11EdgeS001G021082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P07AtanDown ^ 2) 3 2 q11EdgeS001G021082P07AtanH4 q11EdgeS001G021082P07AtanH3 q11EdgeS001G021082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc8fa56624083292 : q11EdgeS001G021082P07AtanH2 = N3.frac (135356413500720565368351438825759813003011006226304005886246367952785515157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanH2_exact : hsum (-q11EdgeS001G021082P07AtanDown ^ 2) 2 4 = q11EdgeS001G021082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge8 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (-8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P07AtanH2 = N3.frac (135356413500720565368351438825759813003011006226304005886246367952785515157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc8fa56624083292
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P07AtanH3 = N3.frac (15987658392784035071568430383235963736385481302711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dc59c19e6b66fc8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8641796944158157993929 : Int) * (15987658392784035071568430383235963736385481302711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-138162097443005601912493746288982543141050766623730777823461909349241519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH3) = N3.frac (-138162097443005601912493746288982543141050766623730777823461909349241519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-138162097443005601912493746288982543141050766623730777823461909349241519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135356413500720565368351438825759813003011006226304005886246367952785515157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH3)) = N3.frac (135356413500720565368351438825759813003011006226304005886246367952785515157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135356413500720565368351438825759813003011006226304005886246367952785515157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135356413500720565368351438825759813003011006226304005886246367952785515157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH3)) = q11EdgeS001G021082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P07AtanDown ^ 2) 2 3 q11EdgeS001G021082P07AtanH3 q11EdgeS001G021082P07AtanH2 q11EdgeS001G021082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_383e766e2c22c610 : q11EdgeS001G021082P07AtanH1 = N3.frac (818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanH1_exact : hsum (-q11EdgeS001G021082P07AtanDown ^ 2) 1 5 = q11EdgeS001G021082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge8 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (-8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P07AtanH1 = N3.frac (818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_383e766e2c22c610
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P07AtanH2 = N3.frac (135356413500720565368351438825759813003011006226304005886246367952785515157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc8fa56624083292
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8641796944158157993929 : Int) * (135356413500720565368351438825759813003011006226304005886246367952785515157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1169722640562735022422869875177107274997974911798581320464181844368546734498503231872839943481853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH2) = N3.frac (-1169722640562735022422869875177107274997974911798581320464181844368546734498503231872839943481853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1169722640562735022422869875177107274997974911798581320464181844368546734498503231872839943481853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH2)) = N3.frac (818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH2)) = q11EdgeS001G021082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P07AtanDown ^ 2) 1 4 q11EdgeS001G021082P07AtanH2 q11EdgeS001G021082P07AtanH1 q11EdgeS001G021082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01b20d6c700f7de4 : q11EdgeS001G021082P07AtanH0 = N3.frac (991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanH0_exact : hsum (-q11EdgeS001G021082P07AtanDown ^ 2) 0 6 = q11EdgeS001G021082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge8 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (-8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P07AtanH0 = N3.frac (991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01b20d6c700f7de4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P07AtanH1 = N3.frac (818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_383e766e2c22c610
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8641796944158157993929 : Int) * (818845840907862176654814747249746242297047316371915572468218473478448954222051102063221883640136201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2358766495231393519774619597217576799260750691494076044686412035548978093109989096145323508651098474530835449899497041243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH1) = N3.frac (-2358766495231393519774619597217576799260750691494076044686412035548978093109989096145323508651098474530835449899497041243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2358766495231393519774619597217576799260750691494076044686412035548978093109989096145323508651098474530835449899497041243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH1)) = N3.frac (991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P07AtanDown ^ 2)) * q11EdgeS001G021082P07AtanH1)) = q11EdgeS001G021082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P07AtanDown ^ 2) 0 5 q11EdgeS001G021082P07AtanH1 q11EdgeS001G021082P07AtanH0 q11EdgeS001G021082P07AtanH1_exact hBridge33
theorem q11EdgeS001G021082P07AtanP0_exact : (q11EdgeS001G021082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_34ac60f77f020b7f : q11EdgeS001G021082P07AtanP1 = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanP1_exact : (q11EdgeS001G021082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P07AtanP1 = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34ac60f77f020b7f
  have hBridge2 : q11EdgeS001G021082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge10 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8641796944158157993929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P07AtanP0 * (q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8641796944158157993929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8641796944158157993929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P07AtanP0 * (q11EdgeS001G021082P07AtanDown ^ 2)) = q11EdgeS001G021082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07AtanDown ^ 2) 0 q11EdgeS001G021082P07AtanP0 q11EdgeS001G021082P07AtanP1 q11EdgeS001G021082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2750c3b0d024410f : q11EdgeS001G021082P07AtanP2 = N3.frac (74680654424061277673234619456995645600857041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanP2_exact : (q11EdgeS001G021082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P07AtanP2 = N3.frac (74680654424061277673234619456995645600857041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2750c3b0d024410f
  have hBridge2 : q11EdgeS001G021082P07AtanP1 = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_34ac60f77f020b7f
  have hBridge3 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge10 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8641796944158157993929 : Int) * (8641796944158157993929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74680654424061277673234619456995645600857041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P07AtanP1 * (q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (74680654424061277673234619456995645600857041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74680654424061277673234619456995645600857041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74680654424061277673234619456995645600857041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P07AtanP1 * (q11EdgeS001G021082P07AtanDown ^ 2)) = q11EdgeS001G021082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07AtanDown ^ 2) 1 q11EdgeS001G021082P07AtanP1 q11EdgeS001G021082P07AtanP2 q11EdgeS001G021082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_babc560aa8144f08 : q11EdgeS001G021082P07AtanP3 = N3.frac (645375051189584171954308795564235333764665563288202487447674904089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanP3_exact : (q11EdgeS001G021082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P07AtanP3 = N3.frac (645375051189584171954308795564235333764665563288202487447674904089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_babc560aa8144f08
  have hBridge2 : q11EdgeS001G021082P07AtanP2 = N3.frac (74680654424061277673234619456995645600857041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2750c3b0d024410f
  have hBridge3 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge10 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74680654424061277673234619456995645600857041 : Int) * (8641796944158157993929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (645375051189584171954308795564235333764665563288202487447674904089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P07AtanP2 * (q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (645375051189584171954308795564235333764665563288202487447674904089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (645375051189584171954308795564235333764665563288202487447674904089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (645375051189584171954308795564235333764665563288202487447674904089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P07AtanP2 * (q11EdgeS001G021082P07AtanDown ^ 2)) = q11EdgeS001G021082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07AtanDown ^ 2) 2 q11EdgeS001G021082P07AtanP2 q11EdgeS001G021082P07AtanP3 q11EdgeS001G021082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_15d57ce5f6f316b0 : q11EdgeS001G021082P07AtanP4 = N3.frac (5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanP4_exact : (q11EdgeS001G021082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P07AtanP4 = N3.frac (5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15d57ce5f6f316b0
  have hBridge2 : q11EdgeS001G021082P07AtanP3 = N3.frac (645375051189584171954308795564235333764665563288202487447674904089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_babc560aa8144f08
  have hBridge3 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge10 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (645375051189584171954308795564235333764665563288202487447674904089 : Int) * (8641796944158157993929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P07AtanP3 * (q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P07AtanP3 * (q11EdgeS001G021082P07AtanDown ^ 2)) = q11EdgeS001G021082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07AtanDown ^ 2) 3 q11EdgeS001G021082P07AtanP3 q11EdgeS001G021082P07AtanP4 q11EdgeS001G021082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c2ec65ad33a18a95 : q11EdgeS001G021082P07AtanP5 = N3.frac (48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanP5_exact : (q11EdgeS001G021082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P07AtanP5 = N3.frac (48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2ec65ad33a18a95
  have hBridge2 : q11EdgeS001G021082P07AtanP4 = N3.frac (5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15d57ce5f6f316b0
  have hBridge3 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge10 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5577200145206063285253486574835313725578546514053106112151766240348885370202073719275681 : Int) * (8641796944158157993929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P07AtanP4 * (q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P07AtanP4 * (q11EdgeS001G021082P07AtanDown ^ 2)) = q11EdgeS001G021082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07AtanDown ^ 2) 4 q11EdgeS001G021082P07AtanP4 q11EdgeS001G021082P07AtanP5 q11EdgeS001G021082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4ff14413b28dbc1 : q11EdgeS001G021082P07AtanP6 = N3.frac (416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanP6_exact : (q11EdgeS001G021082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P07AtanP6 = N3.frac (416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a4ff14413b28dbc1
  have hBridge2 : q11EdgeS001G021082P07AtanP5 = N3.frac (48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2ec65ad33a18a95
  have hBridge3 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92961265827 : Int) * (92961265827 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8641796944158157993929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P07AtanDown ^ 2) = (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanDown) := pow_two q11EdgeS001G021082P07AtanDown
  have hBridge10 : (q11EdgeS001G021082P07AtanDown ^ 2) = N3.frac (8641796944158157993929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48197031171800192735480499023279952181914824449490847585283110029718658924186315496921630452115277605875340649 : Int) * (8641796944158157993929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P07AtanP5 * (q11EdgeS001G021082P07AtanDown ^ 2)) = N3.frac (416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P07AtanP5 * (q11EdgeS001G021082P07AtanDown ^ 2)) = q11EdgeS001G021082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P07AtanDown ^ 2) 5 q11EdgeS001G021082P07AtanP5 q11EdgeS001G021082P07AtanP6 q11EdgeS001G021082P07AtanP5_exact hBridge19
def q11EdgeS001G021082P07AtanSeries : QI := ⟨((1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Rat) / (5005 * 2 ^ 520)), ((1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G021082P07AtanShifted : QI := ⟨((1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Rat) / (5005 * 2 ^ 520)), ((1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G021082P07AtanPositive : QI := ⟨((487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G021082P07AtanValue : QI := ⟨((1634368120975 : Rat) / 1099511627776), ((1634368120977 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5218eb458e6e7718 : q11EdgeS001G021082P07AtanSeries.lo = N3.frac (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_883f3b5581dbdd8e : q11EdgeS001G021082P07AtanSeries.hi = N3.frac (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanSeries_exact : atser q11EdgeS001G021082P07AtanRatio = q11EdgeS001G021082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P07AtanRatio q11EdgeS001G021082P07AtanDown q11EdgeS001G021082P07AtanUp q11EdgeS001G021082P07AtanH0 q11EdgeS001G021082P07AtanP6 q11EdgeS001G021082P07AtanSeries
    q11EdgeS001G021082P07AtanDown_exact q11EdgeS001G021082P07AtanUp_exact q11EdgeS001G021082P07AtanH0_exact q11EdgeS001G021082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P07AtanDown = N3.frac (92961265827) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082P07AtanUp = N3.frac (23240316457) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G021082P07AtanH0 = N3.frac (991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01b20d6c700f7de4
  have hBridge7 : q11EdgeS001G021082P07AtanP6 = N3.frac (416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a4ff14413b28dbc1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92961265827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92961265827 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (92961265827 : Int) * (991807436568228413497754261623941994817675979547756976395117440232600356383373870836268137504201966628291885759608287908517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (92199674760014522169619208782345376487874633133091651524260276546346546441209754729936285123178307349228824891046061871655998694348559 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanH0) = N3.frac (92199674760014522169619208782345376487874633133091651524260276546346546441209754729936285123178307349228824891046061871655998694348559) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92961265827 : Int) * (416508956697958390323551775469634830289559463102761184127347033869172726296638111615626668406214154197399584866285358437095348919921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38719199842925342071052721138230541225165768632219180655359600635792138149840088750319567168900456407034430640894199455708797988690093416839667 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanP6) = N3.frac (38719199842925342071052721138230541225165768632219180655359600635792138149840088750319567168900456407034430640894199455708797988690093416839667) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38719199842925342071052721138230541225165768632219180655359600635792138149840088750319567168900456407034430640894199455708797988690093416839667 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38719199842925342071052721138230541225165768632219180655359600635792138149840088750319567168900456407034430640894199455708797988690093416839667 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanP6) / (13 : Rat)) = N3.frac (38719199842925342071052721138230541225165768632219180655359600635792138149840088750319567168900456407034430640894199455708797988690093416839667) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((92199674760014522169619208782345376487874633133091651524260276546346546441209754729936285123178307349228824891046061871655998694348559 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38719199842925342071052721138230541225165768632219180655359600635792138149840088750319567168900456407034430640894199455708797988690093416839667 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanH0) - ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanP6) / (13 : Rat))) = N3.frac (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((92199674760014522169619208782345376487874633133091651524260276546346546441209754729936285123178307349228824891046061871655998694348559 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38719199842925342071052721138230541225165768632219180655359600635792138149840088750319567168900456407034430640894199455708797988690093416839667 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1449013375906901237624379221557767602595745102234145539237304435903611527870989758007973932039718870073678062614280192905212802123603994187412356349092685276787 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanH0) + ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanP6) / (13 : Rat))) = N3.frac (1449013375906901237624379221557767602595745102234145539237304435903611527870989758007973932039718870073678062614280192905212802123603994187412356349092685276787) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23240316457 : Int) * 1099511627776 - (92961265827 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G021082P07AtanUp - q11EdgeS001G021082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1449013375906901237624379221557767602595745102234145539237304435903611527870989758007973932039718870073678062614280192905212802123603994187412356349092685276787 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanH0) + ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P07AtanUp - q11EdgeS001G021082P07AtanDown)) = N3.frac (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P07AtanSeries.lo = N3.frac (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5218eb458e6e7718
  have hBridge52 : q11EdgeS001G021082P07AtanSeries.hi = N3.frac (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_883f3b5581dbdd8e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanH0) - ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanP6) / (13 : Rat))) = q11EdgeS001G021082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanH0) + ((q11EdgeS001G021082P07AtanDown * q11EdgeS001G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P07AtanUp - q11EdgeS001G021082P07AtanDown)) = q11EdgeS001G021082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_774097f92b5518b4 : q11EdgeS001G021082P07AtanShifted.lo = N3.frac (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8af535ce4fd8697b : q11EdgeS001G021082P07AtanShifted.hi = N3.frac (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanShifted_exact : atanS q11EdgeS001G021082P07AtanReduced = q11EdgeS001G021082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P07AtanReduced q11EdgeS001G021082P07AtanRatio q11EdgeS001G021082P07AtanIndex q11EdgeS001G021082P07AtanSeries q11EdgeS001G021082P07AtanShifted
    q11EdgeS001G021082P07AtanIndex_exact q11EdgeS001G021082P07AtanRatio_exact q11EdgeS001G021082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P07AtanSeries.lo = N3.frac (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5218eb458e6e7718
  have hBridge5 : q11EdgeS001G021082P07AtanSeries.hi = N3.frac (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_883f3b5581dbdd8e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P07AtanSeries.lo) = N3.frac (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P07AtanSeries.hi) = N3.frac (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P07AtanShifted.lo = N3.frac (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774097f92b5518b4
  have hBridge17 : q11EdgeS001G021082P07AtanShifted.hi = N3.frac (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8af535ce4fd8697b
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P07AtanSeries.lo) = q11EdgeS001G021082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P07AtanSeries.hi) = q11EdgeS001G021082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_12bde708a5a3148b : q11EdgeS001G021082P07AtanPositive.lo = N3.frac (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a660397849d8d9ab : q11EdgeS001G021082P07AtanPositive.hi = N3.frac (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P07AtanPositive_exact : atanP q11EdgeS001G021082P07AtanMagnitude = q11EdgeS001G021082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P07AtanMagnitude q11EdgeS001G021082P07AtanReduced q11EdgeS001G021082P07AtanShifted q11EdgeS001G021082P07AtanPositive
    q11EdgeS001G021082P07AtanReduced_exact q11EdgeS001G021082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P07AtanMagnitude = N3.frac (1278558465535085227) (108099278250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (108099278250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108099278249999999 rfl
  have hInt7 : (1 : Int) * 108099278250000000 < (1278558465535085227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170459187285085226 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P07AtanShifted.lo = N3.frac (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774097f92b5518b4
  have hBridge24 : q11EdgeS001G021082P07AtanShifted.hi = N3.frac (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8af535ce4fd8697b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1449013375922525589118710762675832496730859899594417272941342616513661608453914743560766858968421002119510839929935126695475442271195711305687194217050667607667 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P07AtanShifted.hi) = N3.frac (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1449013375906871423840500169044372892000468664717402161595457627134506900978500198061598555171381124006958009262846776393619313590023098412961064977161718733197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P07AtanShifted.lo) = N3.frac (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P07AtanPositive.lo = N3.frac (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12bde708a5a3148b
  have hBridge46 : q11EdgeS001G021082P07AtanPositive.hi = N3.frac (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a660397849d8d9ab
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P07AtanShifted.hi) = q11EdgeS001G021082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P07AtanShifted.lo) = q11EdgeS001G021082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P07AtanValue_exact : atanI q11EdgeS001G021082P07AtanArgument = q11EdgeS001G021082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P07AtanArgument q11EdgeS001G021082P07AtanMagnitude q11EdgeS001G021082P07AtanPositive q11EdgeS001G021082P07AtanValue
    q11EdgeS001G021082P07AtanMagnitude_exact q11EdgeS001G021082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P07AtanArgument = N3.frac (1278558465535085227) (108099278250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (108099278250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108099278249999999 rfl
  have hInt7 : (0 : Int) * 108099278250000000 ≤ (1278558465535085227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1278558465535085227 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P07AtanPositive.lo = N3.frac (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12bde708a5a3148b
  have hBridge10 : q11EdgeS001G021082P07AtanPositive.hi = N3.frac (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a660397849d8d9ab
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1634368120975 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 296029313875548578372074350902535347112709012949406369729270825682388890762625059351789624101872070300348781108532848427838975716897339632740966185299245048901416527748661248 rfl
  have hInt13 : (487059440484193611116123111841929516375127644701353884309483229024903419440753819166417257884211607563547216702791493570505197562871040799850480185845746841924424557008843673 : Int) * 1099511627776 < ((1634368120975 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31637085974855222816245937749907328024176855859504415698006640264034102257482863592025712139950935830454975972635914680183671663345788211897219426397292551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P07AtanPositive.lo) = N3.frac (1634368120975) 1099511627776 := root129_rdn_cert (1634368120975 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1634368120977 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 296654556041808889072877623722926680501310228324376282934811310544314078243014970154535775770756894276999603352574257697263169476050675393638587269006811327319828135344603135 rfl
  have hInt17 : (487059440484492190625173602685775720346782579939725181077232420281849941512791759564294520245343333818291486229671086474043129935487971134493188356063936145898096136922795111 : Int) * 1099511627776 ≤ (1634368120977 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31011843808594912115442664929515994635575640484534502492466155402108914777092952789279560471066111853804153728594505410759477904192452450999598342689726272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G021082P07AtanPositive.hi) = N3.frac (1634368120977) 1099511627776 := root129_rup_cert (1634368120977 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P07AtanValue.lo = N3.frac (1634368120975) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G021082P07AtanValue.hi = N3.frac (1634368120977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634368120975 : Int) * 1099511627776 = (1634368120975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P07AtanPositive.lo) = q11EdgeS001G021082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634368120977 : Int) * 1099511627776 = (1634368120977 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P07AtanPositive.hi) = q11EdgeS001G021082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P07 : EV := ⟨⟨((-879828440313 : Rat) / 1099511627776), ((-439914220155 : Rat) / 549755813888)⟩, ⟨((67913773277 : Rat) / 274877906944), ((271655093109 : Rat) / 1099511627776)⟩, ⟨((1634368120975 : Rat) / 1099511627776), ((1634368120977 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G021082P07AtU_exact : edge q11EdgeS001G021082P07U q11EdgeS001G021082Y = q11EdgeS001G021082P07 := by
  refine q11Edge082_exact q11EdgeS001G021082P07U q11EdgeS001G021082Y q11EdgeS001G021082P07LogArgument q11EdgeS001G021082P07AtanArgument q11EdgeS001G021082P07LogValue q11EdgeS001G021082P07AtanValue q11EdgeS001G021082P07
    q11EdgeS001G021082P07LogArgument_exact q11EdgeS001G021082P07AtanArgument_exact q11EdgeS001G021082P07LogValue_exact q11EdgeS001G021082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P07U = N3.frac (1278558465535085227) (1002228304944255625) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (1002228304944255625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002228304944255624 rfl
  have hInt18 : (0 : Int) * 1002228304944255625 ≤ (1278558465535085227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1278558465535085227 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P07LogValue.lo = N3.frac (67913773277) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G021082P07LogValue.hi = N3.frac (271655093109) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (67913773277 : Int) * (274877906944 : Int) = (67913773277 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.lo) = N3.frac (67913773277) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271655093109 : Int) * (1099511627776 : Int) = (271655093109 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.hi) = N3.frac (271655093109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P07AtanValue.lo = N3.frac (1634368120975) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G021082P07AtanValue.hi = N3.frac (1634368120977) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((67913773277 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-206964133667 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.lo) - (1 : Rat)) = N3.frac (-206964133667) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1002228304944255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275490418743109952796098560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1278558465535085227 : Int) * (-206964133667 : Int) * (275490418743109952796098560000 : Int) = (-264615745162077791599065037409 : Int) * 1002228304944255625 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.lo) - (1 : Rat))) = N3.frac (-264615745162077791599065037409) (275490418743109952796098560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (1634368120975 : Int) * (13774520937155497639804928 : Int) = (2208425178402577328671875 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P07AtanValue.lo) = N3.frac (2208425178402577328671875) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275490418743109952796098560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275490418743109952796098560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-264615745162077791599065037409 : Int) * 13774520937155497639804928 + (2208425178402577328671875 : Int) * 275490418743109952796098560000) * (275490418743109952796098560000 : Int) = (-220447241594026245025627537409 : Int) * 275490418743109952796098560000 * 13774520937155497639804928 := rfl
  have hBridge57 : ((q11EdgeS001G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P07AtanValue.lo)) = N3.frac (-220447241594026245025627537409) (275490418743109952796098560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271655093109 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827856534667 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827856534667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1002228304944255625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1101961674972439811184394240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1278558465535085227 : Int) * (-827856534667 : Int) * (1101961674972439811184394240000 : Int) = (-1058462980647032607930725064409 : Int) * 1002228304944255625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1058462980647032607930725064409) (1101961674972439811184394240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (1634368120977 : Int) * (13774520937155497639804928 : Int) = (2208425178405279810628125 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P07AtanValue.hi) = N3.frac (2208425178405279810628125) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1101961674972439811184394240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1101961674972439811184394240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1058462980647032607930725064409 : Int) * 13774520937155497639804928 + (2208425178405279810628125 : Int) * 1101961674972439811184394240000) * (1101961674972439811184394240000 : Int) = (-881788966374610223080475064409 : Int) * 1101961674972439811184394240000 * 13774520937155497639804928 := rfl
  have hBridge77 : ((q11EdgeS001G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P07AtanValue.hi)) = N3.frac (-881788966374610223080475064409) (1101961674972439811184394240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275490418743109952796098560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-879828440313 : Int) * 275490418743109952796098560000 ≤ (-220447241594026245025627537409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148761957865692863765325807616 rfl
  have hInt80 : (-220447241594026245025627537409 : Int) * 1099511627776 < ((-879828440313 : Int)+1) * 275490418743109952796098560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126728460877417089030772752383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P07AtanValue.lo))) = N3.frac (-879828440313) 1099511627776 := root129_rdn_cert (-879828440313 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1101961674972439811184394240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-879828440310 : Int)-1) * 1101961674972439811184394240000 < (-881788966374610223080475064409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34627207945294690814175215615 rfl
  have hInt84 : (-881788966374610223080475064409 : Int) * 1099511627776 ≤ (-879828440310 : Int) * 1101961674972439811184394240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1067334467027145120370219024384 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P07AtanValue.hi))) = N3.frac (-879828440310) 1099511627776 := root129_rup_cert (-879828440310 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P07.g.lo = N3.frac (-879828440313) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-879828440313 : Int) * 1099511627776 = (-879828440313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P07AtanValue.lo))) = q11EdgeS001G021082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P07.g.hi = N3.frac (-439914220155) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-879828440310 : Int) * 549755813888 = (-439914220155 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P07AtanValue.hi))) = q11EdgeS001G021082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P07.l.lo = N3.frac (67913773277) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (67913773277 : Int) * 274877906944 = (67913773277 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.lo) = q11EdgeS001G021082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P07.l.hi = N3.frac (271655093109) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271655093109 : Int) * 1099511627776 = (271655093109 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P07LogValue.hi) = q11EdgeS001G021082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P07.a.lo = N3.frac (1634368120975) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1634368120975 : Int) * 1099511627776 = (1634368120975 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G021082P07AtanValue.lo = q11EdgeS001G021082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P07.a.hi = N3.frac (1634368120977) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1634368120977 : Int) * 1099511627776 = (1634368120977 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G021082P07AtanValue.hi = q11EdgeS001G021082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P07_exact : edge (q11EdgeS001G021082X - pinnedEdge 7) q11EdgeS001G021082Y = q11EdgeS001G021082P07 := by
  rw [q11EdgeS001G021082P07U_exact]
  exact q11EdgeS001G021082P07AtU_exact

end Li2Lean.P0.Q11Data
end
