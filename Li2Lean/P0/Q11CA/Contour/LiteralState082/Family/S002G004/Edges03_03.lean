/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G004.Coordinates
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
def q11EdgeS002G004082P03U : Rat := ((88906734518091546159 : Rat) / 50210610786775611250)
def q11EdgeS002G004082P03LogArgument : Rat := ((7959630644016909980238969613423227653281 : Rat) / 2521105435581067366986587457811126562500)
def q11EdgeS002G004082P03AtanArgument : Rat := ((88906734518091546159 : Rat) / 7431231482500000000)
theorem q11EdgeS002G004082P03U_exact : q11EdgeS002G004082X - pinnedEdge 3 = q11EdgeS002G004082P03U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50210610786775611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (20 : Int) * 200842443147102445000) * (50210610786775611250 : Int) = (88906734518091546159 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 3) = N3.frac (88906734518091546159) (50210610786775611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P03U = N3.frac (88906734518091546159) (50210610786775611250) := rfl
  have hInt9 : (50210610786775611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50210610786775611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88906734518091546159 : Int) * 50210610786775611250 = (88906734518091546159 : Int) * 50210610786775611250 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 3) = q11EdgeS002G004082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P03LogArgument_exact : q11EdgeS002G004082P03U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P03LogArgument := by
  have hBridge1 : q11EdgeS002G004082P03U = N3.frac (88906734518091546159) (50210610786775611250) := rfl
  have hInt2 : (50210610786775611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50210610786775611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2521105435581067366986587457811126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88906734518091546159 : Int) * (88906734518091546159 : Int) * (2521105435581067366986587457811126562500 : Int) = (7904407442670410832432719613423227653281 : Int) * 50210610786775611250 * 50210610786775611250 := rfl
  have hBridge6 : (q11EdgeS002G004082P03U * q11EdgeS002G004082P03U) = N3.frac (7904407442670410832432719613423227653281) (2521105435581067366986587457811126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03U ^ 2) = (q11EdgeS002G004082P03U * q11EdgeS002G004082P03U) := pow_two q11EdgeS002G004082P03U
  have hBridge8 : (q11EdgeS002G004082P03U ^ 2) = N3.frac (7904407442670410832432719613423227653281) (2521105435581067366986587457811126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt10 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5944985186000000 : Int) * (5944985186000000 : Int) * (1613507478771883114871415972999121 : Int) = (35342848861759454596000000000000 : Int) * 40168488629420489 * 40168488629420489 := rfl
  have hBridge14 : (q11EdgeS002G004082Y * q11EdgeS002G004082Y) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G004082Y ^ 2) = (q11EdgeS002G004082Y * q11EdgeS002G004082Y) := pow_two q11EdgeS002G004082Y
  have hBridge16 : (q11EdgeS002G004082Y ^ 2) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := hBridge15.trans hBridge14
  have hInt17 : (2521105435581067366986587457811126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2521105435581067366986587457811126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7904407442670410832432719613423227653281 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 2521105435581067366986587457811126562500) * (2521105435581067366986587457811126562500 : Int) = (7959630644016909980238969613423227653281 : Int) * 2521105435581067366986587457811126562500 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P03U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (7959630644016909980238969613423227653281) (2521105435581067366986587457811126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P03LogArgument = N3.frac (7959630644016909980238969613423227653281) (2521105435581067366986587457811126562500) := rfl
  have hInt23 : (2521105435581067366986587457811126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2521105435581067366986587457811126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7959630644016909980238969613423227653281 : Int) * 2521105435581067366986587457811126562500 = (7959630644016909980238969613423227653281 : Int) * 2521105435581067366986587457811126562500 := rfl
  have hBridge26 : ((q11EdgeS002G004082P03U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P03AtanArgument_exact : q11EdgeS002G004082P03U / q11EdgeS002G004082Y = q11EdgeS002G004082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P03U = N3.frac (88906734518091546159) (50210610786775611250) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (50210610786775611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7431231482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88906734518091546159 : Int) * 40168488629420489 * (7431231482500000000 : Int) = (88906734518091546159 : Int) * 50210610786775611250 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P03U / q11EdgeS002G004082Y) = N3.frac (88906734518091546159) (7431231482500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P03AtanArgument = N3.frac (88906734518091546159) (7431231482500000000) := rfl
  have hInt10 : (7431231482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7431231482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88906734518091546159 : Int) * 7431231482500000000 = (88906734518091546159 : Int) * 7431231482500000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P03U / q11EdgeS002G004082Y) = q11EdgeS002G004082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P03LogK : Int := 2
def q11EdgeS002G004082P03LogDown : Rat := ((867844153043 : Rat) / 1099511627776)
def q11EdgeS002G004082P03LogUp : Rat := ((216961038261 : Rat) / 274877906944)
def q11EdgeS002G004082P03LogY : Rat := ((-231667474733 : Rat) / 1967355780819)
theorem q11EdgeS002G004082P03LogK_exact : logRed q11EdgeS002G004082P03LogArgument = q11EdgeS002G004082P03LogK := by
  have hBridge1 : q11EdgeS002G004082P03LogArgument = N3.frac (7959630644016909980238969613423227653281) (2521105435581067366986587457811126562500) := rfl
  have hInt2 : (2521105435581067366986587457811126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-692240489536873470044205688793467061879 : Int) * 7959630644016909980238969613423227653281 + (2185540729785868243869990919261345028118 : Int) * 2521105435581067366986587457811126562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P03LogArgument.num = (7959630644016909980238969613423227653281 : Int) ∧ q11EdgeS002G004082P03LogArgument.den = (2521105435581067366986587457811126562500 : Nat) := N3.canonical hInt2 (-692240489536873470044205688793467061879) (2185540729785868243869990919261345028118) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7959630644016909980238969613423227653281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7959630644016909980238969613423227653281 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7959630644016909980238969613423227653281 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2521105435581067366986587457811126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2521105435581067366986587457811126562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2521105435581067366986587457811126562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2521105435581067366986587457811126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7959630644016909980238969613423227653281 : Int) * 1 * (10084421742324269467946349831244506250000 : Int) = (7959630644016909980238969613423227653281 : Int) * 2521105435581067366986587457811126562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P03LogArgument / pow2z (2 : Int)) = N3.frac (7959630644016909980238969613423227653281) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10084421742324269467946349831244506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10084421742324269467946349831244506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7959630644016909980238969613423227653281 : Int) * 3 ≤ (4 : Int) * 10084421742324269467946349831244506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16458795037246347931068490484708342040157 rfl
  have hBridge42 : (q11EdgeS002G004082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10084421742324269467946349831244506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10084421742324269467946349831244506249999 rfl
  have hInt45 : (2 : Int) * 10084421742324269467946349831244506250000 ≤ (7959630644016909980238969613423227653281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3710048447402191004824209177780670459843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7959630644016909980238969613423227653281 : Int) - (Nat.log2 2521105435581067366986587457811126562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G004082P03LogDown_exact : rdn (q11EdgeS002G004082P03LogArgument / pow2z q11EdgeS002G004082P03LogK) = q11EdgeS002G004082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogArgument = N3.frac (7959630644016909980238969613423227653281) (2521105435581067366986587457811126562500) := rfl
  have hInt10 : (2521105435581067366986587457811126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7959630644016909980238969613423227653281 : Int) * 1 * (10084421742324269467946349831244506250000 : Int) = (7959630644016909980238969613423227653281 : Int) * 2521105435581067366986587457811126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P03LogArgument / pow2z q11EdgeS002G004082P03LogK) = N3.frac (7959630644016909980238969613423227653281) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10084421742324269467946349831244506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867844153043 : Int) * 10084421742324269467946349831244506250000 ≤ (7959630644016909980238969613423227653281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2943864968605267264199991488838838383056 rfl
  have hInt18 : (7959630644016909980238969613423227653281 : Int) * 1099511627776 < ((867844153043 : Int)+1) * 10084421742324269467946349831244506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7140556773719002203746358342405667866943 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P03LogArgument / pow2z q11EdgeS002G004082P03LogK)) = N3.frac (867844153043) 1099511627776 := root129_rdn_cert (867844153043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P03LogDown = N3.frac (867844153043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867844153043 : Int) * 1099511627776 = (867844153043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P03LogArgument / pow2z q11EdgeS002G004082P03LogK)) = q11EdgeS002G004082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P03LogUp_exact : rup (q11EdgeS002G004082P03LogArgument / pow2z q11EdgeS002G004082P03LogK) = q11EdgeS002G004082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogArgument = N3.frac (7959630644016909980238969613423227653281) (2521105435581067366986587457811126562500) := rfl
  have hInt10 : (2521105435581067366986587457811126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7959630644016909980238969613423227653281 : Int) * 1 * (10084421742324269467946349831244506250000 : Int) = (7959630644016909980238969613423227653281 : Int) * 2521105435581067366986587457811126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P03LogArgument / pow2z q11EdgeS002G004082P03LogK) = N3.frac (7959630644016909980238969613423227653281) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10084421742324269467946349831244506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867844153044 : Int)-1) * 10084421742324269467946349831244506250000 < (7959630644016909980238969613423227653281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2943864968605267264199991488838838383055 rfl
  have hInt18 : (7959630644016909980238969613423227653281 : Int) * 1099511627776 ≤ (867844153044 : Int) * 10084421742324269467946349831244506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7140556773719002203746358342405667866944 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P03LogArgument / pow2z q11EdgeS002G004082P03LogK)) = N3.frac (867844153044) 1099511627776 := root129_rup_cert (867844153044 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P03LogUp = N3.frac (216961038261) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867844153044 : Int) * 274877906944 = (216961038261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P03LogArgument / pow2z q11EdgeS002G004082P03LogK)) = q11EdgeS002G004082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P03LogY_exact : logCoordinate q11EdgeS002G004082P03LogDown = q11EdgeS002G004082P03LogY := by
  have hBridge1 : q11EdgeS002G004082P03LogDown = N3.frac (867844153043) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((867844153043 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-231667474733 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P03LogDown - (1 : Rat)) = N3.frac (-231667474733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((867844153043 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1967355780819 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P03LogDown + (1 : Rat)) = N3.frac (1967355780819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-231667474733 : Int) * 1099511627776 * (1967355780819 : Int) = (-231667474733 : Int) * 1099511627776 * (1967355780819 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P03LogDown - (1 : Rat)) / (q11EdgeS002G004082P03LogDown + (1 : Rat))) = N3.frac (-231667474733) (1967355780819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P03LogDown = ((q11EdgeS002G004082P03LogDown - (1 : Rat)) / (q11EdgeS002G004082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P03LogDown = N3.frac (-231667474733) (1967355780819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt23 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-231667474733 : Int) * 1967355780819 = (-231667474733 : Int) * 1967355780819 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P03LogDown = q11EdgeS002G004082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P03LogH0 : Rat := ((37330758384349295391449920899562111155852411813164508690979195147515974961939260112674111412117649728300715158930504121221388 : Rat) / 37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265)
def q11EdgeS002G004082P03LogH1 : Rat := ((3226966130588327627125563667428360746205230809337254937221291959055561119896079347402654309520237907 : Rat) / 9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865)
def q11EdgeS002G004082P03LogH2 : Rat := ((501040058760701856569556247082214944386799258141082067143709950181641436768 : Rat) / 2480365343717973354530321813968443017575433828332568794635017502885920868465)
def q11EdgeS002G004082P03LogH3 : Rat := ((18509434626811469673761722707480964963259982367535 : Rat) / 128168068282153610924894839349685915417802518525813)
def q11EdgeS002G004082P03LogH4 : Rat := ((531585244705972785089012 : Rat) / 4730597383504589872379819)
def q11EdgeS002G004082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P03LogP1 : Rat := ((53669818849165193421289 : Rat) / 3870488768321937168310761)
def q11EdgeS002G004082P03LogP2 : Rat := ((2880449455302207486792281629019159165038421521 : Rat) / 14980683305706266212000695508404847256626268399121)
def q11EdgeS002G004082P03LogP3 : Rat := ((154593200470246029666324723257026261220286274324775786775190117160569 : Rat) / 57982566476524052443565964482379187423841310272709400394065344223307241081)
def q11EdgeS002G004082P03LogP4 : Rat := ((8296989064550783806346823998102805478233792302330935582513620386098044891522256143275953441 : Rat) / 224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641)
def q11EdgeS002G004082P03LogP5 : Rat := ((445297900087945142457567304089520499584258177418490645133629377695415200395090656230022280959824162330362262205449 : Rat) / 868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801)
def q11EdgeS002G004082P03LogP6 : Rat := ((23899057631633677247955470831778176128429648326555119497777868130417599938536774371920469664369498182312165261243488107884692818928403761 : Rat) / 3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561)
theorem q11EdgeS002G004082P03LogH6_exact : hsum (q11EdgeS002G004082P03LogY ^ 2) 6 0 = q11EdgeS002G004082P03LogH6 := by
  have hBridge1 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt2 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge6 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge8 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P03LogH5_exact : hsum (q11EdgeS002G004082P03LogY ^ 2) 5 1 = q11EdgeS002G004082P03LogH5 := by
  have hBridge1 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt2 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge6 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge8 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53669818849165193421289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3870488768321937168310761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH6)) = q11EdgeS002G004082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 5 0 q11EdgeS002G004082P03LogH6 q11EdgeS002G004082P03LogH5 q11EdgeS002G004082P03LogH6_exact hBridge32
theorem q11EdgeS002G004082P03LogH4_exact : hsum (q11EdgeS002G004082P03LogY ^ 2) 4 2 = q11EdgeS002G004082P03LogH4 := by
  have hBridge1 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt2 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge6 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge8 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogH4 = N3.frac (531585244705972785089012) (4730597383504589872379819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42575376451541308851418371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53669818849165193421289 : Int) * (1 : Int) * (42575376451541308851418371 : Int) = (53669818849165193421289 : Int) * 3870488768321937168310761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH5) = N3.frac (53669818849165193421289) (42575376451541308851418371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42575376451541308851418371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4730597383504589872379819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42575376451541308851418371 + (53669818849165193421289 : Int) * 9) * (4730597383504589872379819 : Int) = (531585244705972785089012 : Int) * 9 * 42575376451541308851418371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH5)) = N3.frac (531585244705972785089012) (4730597383504589872379819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4730597383504589872379819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4730597383504589872379819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (531585244705972785089012 : Int) * 4730597383504589872379819 = (531585244705972785089012 : Int) * 4730597383504589872379819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH5)) = q11EdgeS002G004082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 4 1 q11EdgeS002G004082P03LogH5 q11EdgeS002G004082P03LogH4 q11EdgeS002G004082P03LogH5_exact hBridge32
theorem q11EdgeS002G004082P03LogH3_exact : hsum (q11EdgeS002G004082P03LogY ^ 2) 3 3 = q11EdgeS002G004082P03LogH3 := by
  have hBridge1 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt2 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge6 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge8 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogH3 = N3.frac (18509434626811469673761722707480964963259982367535) (128168068282153610924894839349685915417802518525813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P03LogH4 = N3.frac (531585244705972785089012) (4730597383504589872379819) := rfl
  have hInt19 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4730597383504589872379819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18309724040307658703556405621383702202543216932259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53669818849165193421289 : Int) * (531585244705972785089012 : Int) * (18309724040307658703556405621383702202543216932259 : Int) = (28530083786258710029331012299608965816680776468 : Int) * 3870488768321937168310761 * 4730597383504589872379819 := rfl
  have hBridge23 : ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH4) = N3.frac (28530083786258710029331012299608965816680776468) (18309724040307658703556405621383702202543216932259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18309724040307658703556405621383702202543216932259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128168068282153610924894839349685915417802518525813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18309724040307658703556405621383702202543216932259 + (28530083786258710029331012299608965816680776468 : Int) * 7) * (128168068282153610924894839349685915417802518525813 : Int) = (18509434626811469673761722707480964963259982367535 : Int) * 7 * 18309724040307658703556405621383702202543216932259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH4)) = N3.frac (18509434626811469673761722707480964963259982367535) (128168068282153610924894839349685915417802518525813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128168068282153610924894839349685915417802518525813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128168068282153610924894839349685915417802518525813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18509434626811469673761722707480964963259982367535 : Int) * 128168068282153610924894839349685915417802518525813 = (18509434626811469673761722707480964963259982367535 : Int) * 128168068282153610924894839349685915417802518525813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH4)) = q11EdgeS002G004082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 3 2 q11EdgeS002G004082P03LogH4 q11EdgeS002G004082P03LogH3 q11EdgeS002G004082P03LogH4_exact hBridge32
theorem q11EdgeS002G004082P03LogH2_exact : hsum (q11EdgeS002G004082P03LogY ^ 2) 2 4 = q11EdgeS002G004082P03LogH2 := by
  have hBridge1 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt2 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge6 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge8 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogH2 = N3.frac (501040058760701856569556247082214944386799258141082067143709950181641436768) (2480365343717973354530321813968443017575433828332568794635017502885920868465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P03LogH3 = N3.frac (18509434626811469673761722707480964963259982367535) (128168068282153610924894839349685915417802518525813) := rfl
  have hInt19 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128168068282153610924894839349685915417802518525813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (496073068743594670906064362793688603515086765666513758927003500577184173693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53669818849165193421289 : Int) * (18509434626811469673761722707480964963259982367535 : Int) * (496073068743594670906064362793688603515086765666513758927003500577184173693 : Int) = (993398003421437132698376857705268174342498494913661643341289920891452615 : Int) * 3870488768321937168310761 * 128168068282153610924894839349685915417802518525813 := rfl
  have hBridge23 : ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH3) = N3.frac (993398003421437132698376857705268174342498494913661643341289920891452615) (496073068743594670906064362793688603515086765666513758927003500577184173693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496073068743594670906064362793688603515086765666513758927003500577184173693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2480365343717973354530321813968443017575433828332568794635017502885920868465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 496073068743594670906064362793688603515086765666513758927003500577184173693 + (993398003421437132698376857705268174342498494913661643341289920891452615 : Int) * 5) * (2480365343717973354530321813968443017575433828332568794635017502885920868465 : Int) = (501040058760701856569556247082214944386799258141082067143709950181641436768 : Int) * 5 * 496073068743594670906064362793688603515086765666513758927003500577184173693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH3)) = N3.frac (501040058760701856569556247082214944386799258141082067143709950181641436768) (2480365343717973354530321813968443017575433828332568794635017502885920868465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2480365343717973354530321813968443017575433828332568794635017502885920868465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2480365343717973354530321813968443017575433828332568794635017502885920868465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (501040058760701856569556247082214944386799258141082067143709950181641436768 : Int) * 2480365343717973354530321813968443017575433828332568794635017502885920868465 = (501040058760701856569556247082214944386799258141082067143709950181641436768 : Int) * 2480365343717973354530321813968443017575433828332568794635017502885920868465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH3)) = q11EdgeS002G004082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 2 3 q11EdgeS002G004082P03LogH3 q11EdgeS002G004082P03LogH2 q11EdgeS002G004082P03LogH3_exact hBridge32
theorem q11EdgeS002G004082P03LogH1_exact : hsum (q11EdgeS002G004082P03LogY ^ 2) 1 5 = q11EdgeS002G004082P03LogH1 := by
  have hBridge1 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt2 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge6 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge8 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogH1 = N3.frac (3226966130588327627125563667428360746205230809337254937221291959055561119896079347402654309520237907) (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P03LogH2 = N3.frac (501040058760701856569556247082214944386799258141082067143709950181641436768) (2480365343717973354530321813968443017575433828332568794635017502885920868465) := rfl
  have hInt19 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2480365343717973354530321813968443017575433828332568794635017502885920868465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53669818849165193421289 : Int) * (501040058760701856569556247082214944386799258141082067143709950181641436768 : Int) * (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 : Int) = (26890729189861952603695586286248380032376159681686803264065740308963504419517425135969555478553952 : Int) * 3870488768321937168310761 * 2480365343717973354530321813968443017575433828332568794635017502885920868465 := rfl
  have hBridge23 : ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH2) = N3.frac (26890729189861952603695586286248380032376159681686803264065740308963504419517425135969555478553952) (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 + (26890729189861952603695586286248380032376159681686803264065740308963504419517425135969555478553952 : Int) * 3) * (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 : Int) = (3226966130588327627125563667428360746205230809337254937221291959055561119896079347402654309520237907 : Int) * 3 * 9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH2)) = N3.frac (3226966130588327627125563667428360746205230809337254937221291959055561119896079347402654309520237907) (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3226966130588327627125563667428360746205230809337254937221291959055561119896079347402654309520237907 : Int) * 9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 = (3226966130588327627125563667428360746205230809337254937221291959055561119896079347402654309520237907 : Int) * 9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH2)) = q11EdgeS002G004082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 1 4 q11EdgeS002G004082P03LogH2 q11EdgeS002G004082P03LogH1 q11EdgeS002G004082P03LogH2_exact hBridge32
theorem q11EdgeS002G004082P03LogH0_exact : hsum (q11EdgeS002G004082P03LogY ^ 2) 0 6 = q11EdgeS002G004082P03LogH0 := by
  have hBridge1 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt2 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge6 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge8 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P03LogH0 = N3.frac (37330758384349295391449920899562111155852411813164508690979195147515974961939260112674111412117649728300715158930504121221388) (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P03LogH1 = N3.frac (3226966130588327627125563667428360746205230809337254937221291959055561119896079347402654309520237907) (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865) := rfl
  have hInt19 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (53669818849165193421289 : Int) * (3226966130588327627125563667428360746205230809337254937221291959055561119896079347402654309520237907 : Int) * (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 : Int) = (173190687661067095117186632403029913876872286797338681328739938457979482560483281727067877129255203429342317107042558602123 : Int) * 3870488768321937168310761 * 9600226204195397023565604243426337098518563948966704401871678656239792846429685766800054262125051865 := rfl
  have hBridge23 : ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH1) = N3.frac (173190687661067095117186632403029913876872286797338681328739938457979482560483281727067877129255203429342317107042558602123) (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 + (173190687661067095117186632403029913876872286797338681328739938457979482560483281727067877129255203429342317107042558602123 : Int) * 1) * (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 : Int) = (37330758384349295391449920899562111155852411813164508690979195147515974961939260112674111412117649728300715158930504121221388 : Int) * 1 * 37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH1)) = N3.frac (37330758384349295391449920899562111155852411813164508690979195147515974961939260112674111412117649728300715158930504121221388) (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37330758384349295391449920899562111155852411813164508690979195147515974961939260112674111412117649728300715158930504121221388 : Int) * 37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 = (37330758384349295391449920899562111155852411813164508690979195147515974961939260112674111412117649728300715158930504121221388 : Int) * 37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P03LogY ^ 2) * q11EdgeS002G004082P03LogH1)) = q11EdgeS002G004082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 0 5 q11EdgeS002G004082P03LogH1 q11EdgeS002G004082P03LogH0 q11EdgeS002G004082P03LogH1_exact hBridge32
theorem q11EdgeS002G004082P03LogP0_exact : (q11EdgeS002G004082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P03LogP0 := by
  have hBridge1 : q11EdgeS002G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P03LogP1_exact : (q11EdgeS002G004082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P03LogP1 := by
  have hBridge1 : q11EdgeS002G004082P03LogP1 = N3.frac (53669818849165193421289) (3870488768321937168310761) := rfl
  have hBridge2 : q11EdgeS002G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt4 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge8 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge10 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (53669818849165193421289 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1 * 3870488768321937168310761 := rfl
  have hBridge15 : (q11EdgeS002G004082P03LogP0 * (q11EdgeS002G004082P03LogY ^ 2)) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53669818849165193421289 : Int) * 3870488768321937168310761 = (53669818849165193421289 : Int) * 3870488768321937168310761 := rfl
  have hBridge19 : (q11EdgeS002G004082P03LogP0 * (q11EdgeS002G004082P03LogY ^ 2)) = q11EdgeS002G004082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 0 q11EdgeS002G004082P03LogP0 q11EdgeS002G004082P03LogP1 q11EdgeS002G004082P03LogP0_exact hBridge19
theorem q11EdgeS002G004082P03LogP2_exact : (q11EdgeS002G004082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P03LogP2 := by
  have hBridge1 : q11EdgeS002G004082P03LogP2 = N3.frac (2880449455302207486792281629019159165038421521) (14980683305706266212000695508404847256626268399121) := rfl
  have hBridge2 : q11EdgeS002G004082P03LogP1 = N3.frac (53669818849165193421289) (3870488768321937168310761) := rfl
  have hBridge3 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt4 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge8 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge10 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge9.trans hBridge8
  have hInt11 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14980683305706266212000695508404847256626268399121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53669818849165193421289 : Int) * (53669818849165193421289 : Int) * (14980683305706266212000695508404847256626268399121 : Int) = (2880449455302207486792281629019159165038421521 : Int) * 3870488768321937168310761 * 3870488768321937168310761 := rfl
  have hBridge15 : (q11EdgeS002G004082P03LogP1 * (q11EdgeS002G004082P03LogY ^ 2)) = N3.frac (2880449455302207486792281629019159165038421521) (14980683305706266212000695508404847256626268399121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14980683305706266212000695508404847256626268399121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14980683305706266212000695508404847256626268399121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2880449455302207486792281629019159165038421521 : Int) * 14980683305706266212000695508404847256626268399121 = (2880449455302207486792281629019159165038421521 : Int) * 14980683305706266212000695508404847256626268399121 := rfl
  have hBridge19 : (q11EdgeS002G004082P03LogP1 * (q11EdgeS002G004082P03LogY ^ 2)) = q11EdgeS002G004082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 1 q11EdgeS002G004082P03LogP1 q11EdgeS002G004082P03LogP2 q11EdgeS002G004082P03LogP1_exact hBridge19
theorem q11EdgeS002G004082P03LogP3_exact : (q11EdgeS002G004082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P03LogP3 := by
  have hBridge1 : q11EdgeS002G004082P03LogP3 = N3.frac (154593200470246029666324723257026261220286274324775786775190117160569) (57982566476524052443565964482379187423841310272709400394065344223307241081) := rfl
  have hBridge2 : q11EdgeS002G004082P03LogP2 = N3.frac (2880449455302207486792281629019159165038421521) (14980683305706266212000695508404847256626268399121) := rfl
  have hBridge3 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt4 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge8 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge10 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge9.trans hBridge8
  have hInt11 : (14980683305706266212000695508404847256626268399121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57982566476524052443565964482379187423841310272709400394065344223307241081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2880449455302207486792281629019159165038421521 : Int) * (53669818849165193421289 : Int) * (57982566476524052443565964482379187423841310272709400394065344223307241081 : Int) = (154593200470246029666324723257026261220286274324775786775190117160569 : Int) * 14980683305706266212000695508404847256626268399121 * 3870488768321937168310761 := rfl
  have hBridge15 : (q11EdgeS002G004082P03LogP2 * (q11EdgeS002G004082P03LogY ^ 2)) = N3.frac (154593200470246029666324723257026261220286274324775786775190117160569) (57982566476524052443565964482379187423841310272709400394065344223307241081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57982566476524052443565964482379187423841310272709400394065344223307241081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57982566476524052443565964482379187423841310272709400394065344223307241081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154593200470246029666324723257026261220286274324775786775190117160569 : Int) * 57982566476524052443565964482379187423841310272709400394065344223307241081 = (154593200470246029666324723257026261220286274324775786775190117160569 : Int) * 57982566476524052443565964482379187423841310272709400394065344223307241081 := rfl
  have hBridge19 : (q11EdgeS002G004082P03LogP2 * (q11EdgeS002G004082P03LogY ^ 2)) = q11EdgeS002G004082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 2 q11EdgeS002G004082P03LogP2 q11EdgeS002G004082P03LogP3 q11EdgeS002G004082P03LogP2_exact hBridge19
theorem q11EdgeS002G004082P03LogP4_exact : (q11EdgeS002G004082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P03LogP4 := by
  have hBridge1 : q11EdgeS002G004082P03LogP4 = N3.frac (8296989064550783806346823998102805478233792302330935582513620386098044891522256143275953441) (224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641) := rfl
  have hBridge2 : q11EdgeS002G004082P03LogP3 = N3.frac (154593200470246029666324723257026261220286274324775786775190117160569) (57982566476524052443565964482379187423841310272709400394065344223307241081) := rfl
  have hBridge3 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt4 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge8 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge10 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge9.trans hBridge8
  have hInt11 : (57982566476524052443565964482379187423841310272709400394065344223307241081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154593200470246029666324723257026261220286274324775786775190117160569 : Int) * (53669818849165193421289 : Int) * (224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641 : Int) = (8296989064550783806346823998102805478233792302330935582513620386098044891522256143275953441 : Int) * 57982566476524052443565964482379187423841310272709400394065344223307241081 * 3870488768321937168310761 := rfl
  have hBridge15 : (q11EdgeS002G004082P03LogP3 * (q11EdgeS002G004082P03LogY ^ 2)) = N3.frac (8296989064550783806346823998102805478233792302330935582513620386098044891522256143275953441) (224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8296989064550783806346823998102805478233792302330935582513620386098044891522256143275953441 : Int) * 224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641 = (8296989064550783806346823998102805478233792302330935582513620386098044891522256143275953441 : Int) * 224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641 := rfl
  have hBridge19 : (q11EdgeS002G004082P03LogP3 * (q11EdgeS002G004082P03LogY ^ 2)) = q11EdgeS002G004082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 3 q11EdgeS002G004082P03LogP3 q11EdgeS002G004082P03LogP4 q11EdgeS002G004082P03LogP3_exact hBridge19
theorem q11EdgeS002G004082P03LogP5_exact : (q11EdgeS002G004082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P03LogP5 := by
  have hBridge1 : q11EdgeS002G004082P03LogP5 = N3.frac (445297900087945142457567304089520499584258177418490645133629377695415200395090656230022280959824162330362262205449) (868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801) := rfl
  have hBridge2 : q11EdgeS002G004082P03LogP4 = N3.frac (8296989064550783806346823998102805478233792302330935582513620386098044891522256143275953441) (224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641) := rfl
  have hBridge3 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt4 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge8 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge10 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge9.trans hBridge8
  have hInt11 : (224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8296989064550783806346823998102805478233792302330935582513620386098044891522256143275953441 : Int) * (53669818849165193421289 : Int) * (868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801 : Int) = (445297900087945142457567304089520499584258177418490645133629377695415200395090656230022280959824162330362262205449 : Int) * 224420872305866423927507631664511776329005391014806076926870410145865287319135511431689580153572641 * 3870488768321937168310761 := rfl
  have hBridge15 : (q11EdgeS002G004082P03LogP4 * (q11EdgeS002G004082P03LogY ^ 2)) = N3.frac (445297900087945142457567304089520499584258177418490645133629377695415200395090656230022280959824162330362262205449) (868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (445297900087945142457567304089520499584258177418490645133629377695415200395090656230022280959824162330362262205449 : Int) * 868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801 = (445297900087945142457567304089520499584258177418490645133629377695415200395090656230022280959824162330362262205449 : Int) * 868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801 := rfl
  have hBridge19 : (q11EdgeS002G004082P03LogP4 * (q11EdgeS002G004082P03LogY ^ 2)) = q11EdgeS002G004082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 4 q11EdgeS002G004082P03LogP4 q11EdgeS002G004082P03LogP5 q11EdgeS002G004082P03LogP4_exact hBridge19
theorem q11EdgeS002G004082P03LogP6_exact : (q11EdgeS002G004082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P03LogP6 := by
  have hBridge1 : q11EdgeS002G004082P03LogP6 = N3.frac (23899057631633677247955470831778176128429648326555119497777868130417599938536774371920469664369498182312165261243488107884692818928403761) (3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561) := rfl
  have hBridge2 : q11EdgeS002G004082P03LogP5 = N3.frac (445297900087945142457567304089520499584258177418490645133629377695415200395090656230022280959824162330362262205449) (868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801) := rfl
  have hBridge3 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hInt4 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge8 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge10 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge9.trans hBridge8
  have hInt11 : (868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (445297900087945142457567304089520499584258177418490645133629377695415200395090656230022280959824162330362262205449 : Int) * (53669818849165193421289 : Int) * (3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561 : Int) = (23899057631633677247955470831778176128429648326555119497777868130417599938536774371920469664369498182312165261243488107884692818928403761 : Int) * 868618465636867674459726255595926574487739885031959818407413238653303790427036341502658160558170261620369754743925075489801 * 3870488768321937168310761 := rfl
  have hBridge15 : (q11EdgeS002G004082P03LogP5 * (q11EdgeS002G004082P03LogY ^ 2)) = N3.frac (23899057631633677247955470831778176128429648326555119497777868130417599938536774371920469664369498182312165261243488107884692818928403761) (3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23899057631633677247955470831778176128429648326555119497777868130417599938536774371920469664369498182312165261243488107884692818928403761 : Int) * 3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561 = (23899057631633677247955470831778176128429648326555119497777868130417599938536774371920469664369498182312165261243488107884692818928403761 : Int) * 3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561 := rfl
  have hBridge19 : (q11EdgeS002G004082P03LogP5 * (q11EdgeS002G004082P03LogY ^ 2)) = q11EdgeS002G004082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03LogY ^ 2) 5 q11EdgeS002G004082P03LogP5 q11EdgeS002G004082P03LogP6 q11EdgeS002G004082P03LogP5_exact hBridge19
def q11EdgeS002G004082P03LogPositive : QI := ⟨((1264092165441 : Rat) / 1099511627776), ((1264092165447 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082P03LogPositive_exact : logPos q11EdgeS002G004082P03LogArgument q11EdgeS002G004082P03LogK = q11EdgeS002G004082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P03LogArgument q11EdgeS002G004082P03LogK q11EdgeS002G004082P03LogDown q11EdgeS002G004082P03LogUp q11EdgeS002G004082P03LogY q11EdgeS002G004082P03LogH0 q11EdgeS002G004082P03LogP6 q11EdgeS002G004082P03LogPositive
    q11EdgeS002G004082P03LogDown_exact q11EdgeS002G004082P03LogUp_exact q11EdgeS002G004082P03LogY_exact q11EdgeS002G004082P03LogH0_exact q11EdgeS002G004082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P03LogDown = N3.frac (867844153043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P03LogUp = N3.frac (216961038261) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G004082P03LogY = N3.frac (-231667474733) (1967355780819) := rfl
  have hBridge7 : q11EdgeS002G004082P03LogH0 = N3.frac (37330758384349295391449920899562111155852411813164508690979195147515974961939260112674111412117649728300715158930504121221388) (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265) := rfl
  have hBridge8 : q11EdgeS002G004082P03LogP6 = N3.frac (23899057631633677247955470831778176128429648326555119497777868130417599938536774371920469664369498182312165261243488107884692818928403761) (3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (867844153043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 867844153042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1967355780819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1967355780818 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-231667474733 : Int) * 1 < (0 : Int) * 1967355780819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231667474732 rfl
  have hBridge16 : q11EdgeS002G004082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082P03LogY) = N3.frac (231667474733) (1967355780819) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-231667474733) (1967355780819))
  have hInt18 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-231667474733 : Int) * (37330758384349295391449920899562111155852411813164508690979195147515974961939260112674111412117649728300715158930504121221388 : Int) * (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 : Int) = (-8648322524769968292745077894234154016962576038803399533939781596865833337208924178833644438629992568454450244107362642806008273589189404 : Int) * 1967355780819 * 37157567696688228296332734267159081241975539526367170009650455209057995479378776830947043534988394524871372841823461562619265 := rfl
  have hBridge22 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0) = N3.frac (-8648322524769968292745077894234154016962576038803399533939781596865833337208924178833644438629992568454450244107362642806008273589189404) (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8648322524769968292745077894234154016962576038803399533939781596865833337208924178833644438629992568454450244107362642806008273589189404 : Int) * (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 : Int) = (-17296645049539936585490155788468308033925152077606799067879563193731666674417848357667288877259985136908900488214725285612016547178378808 : Int) * 1 * 73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) = N3.frac (-17296645049539936585490155788468308033925152077606799067879563193731666674417848357667288877259985136908900488214725285612016547178378808) (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6614206883199021683476185524886830634202432363053691571607130883767679638189050327156472535683812380228306673817753589473383120604481179009500476896116498351459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231667474733 : Int) * (23899057631633677247955470831778176128429648326555119497777868130417599938536774371920469664369498182312165261243488107884692818928403761 : Int) * (6614206883199021683476185524886830634202432363053691571607130883767679638189050327156472535683812380228306673817753589473383120604481179009500476896116498351459 : Int) = (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813 : Int) * 1967355780819 * 3361978015204530869868222179144819789272088323363581565695431855982409520325528984904735582217281481437156801664375199543348398416517647207854048561 := rfl
  have hBridge32 : ((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) = N3.frac (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813) (6614206883199021683476185524886830634202432363053691571607130883767679638189050327156472535683812380228306673817753589473383120604481179009500476896116498351459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1967355780819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-231667474733 : Int) * (-231667474733 : Int) * (3870488768321937168310761 : Int) = (53669818849165193421289 : Int) * 1967355780819 * 1967355780819 := rfl
  have hBridge37 : (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) = N3.frac (53669818849165193421289) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082P03LogY ^ 2) = (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogY) := pow_two q11EdgeS002G004082P03LogY
  have hBridge39 : (q11EdgeS002G004082P03LogY ^ 2) = N3.frac (53669818849165193421289) (3870488768321937168310761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3870488768321937168310761 - (53669818849165193421289 : Int) * 1) * (3870488768321937168310761 : Int) = (3816818949472771974889472 : Int) * 1 * 3870488768321937168310761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2)) = N3.frac (3816818949472771974889472) (3870488768321937168310761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6614206883199021683476185524886830634202432363053691571607130883767679638189050327156472535683812380228306673817753589473383120604481179009500476896116498351459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3870488768321937168310761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6522491519455414396941326259472303266755534505161900682787629664590470055342211323217266720296591656699385454886397865584847264039727526855683489334001263443968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3816818949472771974889472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813 : Int) * 3870488768321937168310761 * (6522491519455414396941326259472303266755534505161900682787629664590470055342211323217266720296591656699385454886397865584847264039727526855683489334001263443968 : Int) = (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813 : Int) * 6614206883199021683476185524886830634202432363053691571607130883767679638189050327156472535683812380228306673817753589473383120604481179009500476896116498351459 * (3816818949472771974889472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))) = N3.frac (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813) (6522491519455414396941326259472303266755534505161900682787629664590470055342211323217266720296591656699385454886397865584847264039727526855683489334001263443968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6522491519455414396941326259472303266755534505161900682787629664590470055342211323217266720296591656699385454886397865584847264039727526855683489334001263443968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813 : Int) * (3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984 : Int) = (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813 : Int) * 1 * 6522491519455414396941326259472303266755534505161900682787629664590470055342211323217266720296591656699385454886397865584847264039727526855683489334001263443968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2)))) = N3.frac (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813) (3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G004082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G004082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G004082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((216961038261 : Int) * 1099511627776 - (867844153043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G004082P03LogUp - q11EdgeS002G004082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867844153043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (867844153043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (867844153043 : Int) = (1 : Int) * 1099511627776 * (867844153043 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082P03LogUp - q11EdgeS002G004082P03LogDown) / q11EdgeS002G004082P03LogDown) = N3.frac (1) (867844153043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17296645049539936585490155788468308033925152077606799067879563193731666674417848357667288877259985136908900488214725285612016547178378808 : Int) * 3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984 - (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813 : Int) * 73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035) * (179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120 : Int) = (-42440247377911370929373438979511775110597597197837528053662804939665403977539673477354774380544540671372043107018346944503034313478565637175046358796059469322171 : Int) * 73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 * 3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) = N3.frac (-42440247377911370929373438979511775110597597197837528053662804939665403977539673477354774380544540671372043107018346944503034313478565637175046358796059469322171) (179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17105914762976064292515418256329378112390251053996302488008481576560776378813820971343501549544932418750104905068964128835992790326357554295663448017600512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42440247377911370929373438979511775110597597197837528053662804939665403977539673477354774380544540671372043107018346944503034313478565637175046358796059469322171 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120) * (17105914762976064292515418256329378112390251053996302488008481576560776378813820971343501549544932418750104905068964128835992790326357554295663448017600512000000000000000000000 : Int) = (19666415787087031145645536297124154352283934997001073145015747327066050796797869527679002565567809746958627592892890856390168766416023871460350600886725546205532790760258446133 : Int) * 179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) + ((q11EdgeS002G004082P03LogK : Rat) * L2.lo)) = N3.frac (19666415787087031145645536297124154352283934997001073145015747327066050796797869527679002565567809746958627592892890856390168766416023871460350600886725546205532790760258446133) (17105914762976064292515418256329378112390251053996302488008481576560776378813820971343501549544932418750104905068964128835992790326357554295663448017600512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17296645049539936585490155788468308033925152077606799067879563193731666674417848357667288877259985136908900488214725285612016547178378808 : Int) * 3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984 + (5536634330019005745352601014830089111693799316660283879183249914750125282499470529798207350655813710526692973177646125394163051706562522437489670813 : Int) * 73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035) * (179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120 : Int) = (-42440247377302341153071348347522988998966287395551210128830173712955246486917159696279832622266737862799903598860410717453493239685207701487324481327935605532741 : Int) * 73102155609252920740337416538395992025693443842994881192823191073075078577788205705304967197016678856581544232766067202280257956886878035 * 3261245759727707198470663129736151633377767252580950341393814832295235027671105661608633360148295828349692727443198932792423632019863763427841744667000631721984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) = N3.frac (-42440247377302341153071348347522988998966287395551210128830173712955246486917159696279832622266737862799903598860410717453493239685207701487324481327935605532741) (179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867844153043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25624073826431985130840924590784048547968171270278895539522830825176846645987258769782119258308038651319014287053705900511899965870358141218756565240719249244160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42440247377302341153071348347522988998966287395551210128830173712955246486917159696279832622266737862799903598860410717453493239685207701487324481327935605532741 : Int) * 867844153043 + (1 : Int) * 179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120) * (25624073826431985130840924590784048547968171270278895539522830825176846645987258769782119258308038651319014287053705900511899965870358141218756565240719249244160 : Int) = (-6062892482442236898154242533278205924957041346974001421404521023436202118616268729414820694861153255837879663757789582274897594556606293919979709345630854965843 : Int) * 179368516785023895915886472135488339835777198891952268776659815776237926521910811388474834808156270559233100009375941303583299761092506988531295956685034744709120 * 867844153043 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) + ((q11EdgeS002G004082P03LogUp - q11EdgeS002G004082P03LogDown) / q11EdgeS002G004082P03LogDown)) = N3.frac (-6062892482442236898154242533278205924957041346974001421404521023436202118616268729414820694861153255837879663757789582274897594556606293919979709345630854965843) (25624073826431985130840924590784048547968171270278895539522830825176846645987258769782119258308038651319014287053705900511899965870358141218756565240719249244160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25624073826431985130840924590784048547968171270278895539522830825176846645987258769782119258308038651319014287053705900511899965870358141218756565240719249244160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2443702108996580613216488322332768301770035864856614641144068796651539482687688710191928792792133202678586415009852018405141827189479650613666206859657216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6062892482442236898154242533278205924957041346974001421404521023436202118616268729414820694861153255837879663757789582274897594556606293919979709345630854965843 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 25624073826431985130840924590784048547968171270278895539522830825176846645987258769782119258308038651319014287053705900511899965870358141218756565240719249244160) * (2443702108996580613216488322332768301770035864856614641144068796651539482687688710191928792792133202678586415009852018405141827189479650613666206859657216000000000000000000000 : Int) = (2809487969594974795047441441169016077433107579741402592312717912750952672792303090525475683368800111982519068020176092365796135435588835753664846551797318620933261707246748701 : Int) * 25624073826431985130840924590784048547968171270278895539522830825176846645987258769782119258308038651319014287053705900511899965870358141218756565240719249244160 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) + ((q11EdgeS002G004082P03LogUp - q11EdgeS002G004082P03LogDown) / q11EdgeS002G004082P03LogDown)) + ((q11EdgeS002G004082P03LogK : Rat) * L2.hi)) = N3.frac (2809487969594974795047441441169016077433107579741402592312717912750952672792303090525475683368800111982519068020176092365796135435588835753664846551797318620933261707246748701) (2443702108996580613216488322332768301770035864856614641144068796651539482687688710191928792792133202678586415009852018405141827189479650613666206859657216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17105914762976064292515418256329378112390251053996302488008481576560776378813820971343501549544932418750104905068964128835992790326357554295663448017600512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1264092165441 : Int) * 17105914762976064292515418256329378112390251053996302488008481576560776378813820971343501549544932418750104905068964128835992790326357554295663448017600512000000000000000000000 ≤ (19666415787087031145645536297124154352283934997001073145015747327066050796797869527679002565567809746958627592892890856390168766416023871460350600886725546205532790760258446133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102491150481035836242557210922784583404983221206633046449131816201866182303517275950095239737389894108471264818874660727130611409539864302144404057753234155776678147242590208 rfl
  have hInt115 : (19666415787087031145645536297124154352283934997001073145015747327066050796797869527679002565567809746958627592892890856390168766416023871460350600886725546205532790760258446133 : Int) * 1099511627776 < ((1264092165441 : Int)+1) * 17105914762976064292515418256329378112390251053996302488008481576560776378813820971343501549544932418750104905068964128835992790326357554295663448017600512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17003423612495028456272861045406593528985267832789669441559349760358910196510303695393406309807542524641633640250089468108862178916817689993519043959847277844223321852757409791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) + ((q11EdgeS002G004082P03LogK : Rat) * L2.lo))) = N3.frac (1264092165441) 1099511627776 := root129_rdn_cert (1264092165441 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2443702108996580613216488322332768301770035864856614641144068796651539482687688710191928792792133202678586415009852018405141827189479650613666206859657216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1264092165447 : Int)-1) * 2443702108996580613216488322332768301770035864856614641144068796651539482687688710191928792792133202678586415009852018405141827189479650613666206859657216000000000000000000000 < (2809487969594974795047441441169016077433107579741402592312717912750952672792303090525475683368800111982519068020176092365796135435588835753664846551797318620933261707246748701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15226761971031554383482846517943631911873394548444657069140796356028436339253865491085730221114051780405557505856026255983906383924999458860904614687751995881439520123518975 rfl
  have hInt119 : (2809487969594974795047441441169016077433107579741402592312717912750952672792303090525475683368800111982519068020176092365796135435588835753664846551797318620933261707246748701 : Int) * 1099511627776 ≤ (1264092165447 : Int) * 2443702108996580613216488322332768301770035864856614641144068796651539482687688710191928792792133202678586415009852018405141827189479650613666206859657216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2428475347025549058833005475814824669858162470308169984074928000295511046348434844700843062571019150898180857503995992149157920805554651154805302244969464004118560479876481024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) + ((q11EdgeS002G004082P03LogUp - q11EdgeS002G004082P03LogDown) / q11EdgeS002G004082P03LogDown)) + ((q11EdgeS002G004082P03LogK : Rat) * L2.hi))) = N3.frac (1264092165447) 1099511627776 := root129_rup_cert (1264092165447 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082P03LogPositive.lo = N3.frac (1264092165441) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G004082P03LogPositive.hi = N3.frac (1264092165447) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1264092165441 : Int) * 1099511627776 = (1264092165441 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) + ((q11EdgeS002G004082P03LogK : Rat) * L2.lo))) = q11EdgeS002G004082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1264092165447 : Int) * 1099511627776 = (1264092165447 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082P03LogY * q11EdgeS002G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P03LogY) * q11EdgeS002G004082P03LogP6) / ((1 : Rat) - (q11EdgeS002G004082P03LogY ^ 2))))) + ((q11EdgeS002G004082P03LogUp - q11EdgeS002G004082P03LogDown) / q11EdgeS002G004082P03LogDown)) + ((q11EdgeS002G004082P03LogK : Rat) * L2.hi))) = q11EdgeS002G004082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082P03LogValue : QI := ⟨((1264092165441 : Rat) / 1099511627776), ((1264092165447 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082P03LogValue_exact : logI q11EdgeS002G004082P03LogArgument = q11EdgeS002G004082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P03LogArgument q11EdgeS002G004082P03LogK q11EdgeS002G004082P03LogPositive q11EdgeS002G004082P03LogValue q11EdgeS002G004082P03LogK_exact q11EdgeS002G004082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P03LogArgument = N3.frac (7959630644016909980238969613423227653281) (2521105435581067366986587457811126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2521105435581067366986587457811126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2521105435581067366986587457811126562499 rfl
  have hInt7 : (0 : Int) * 2521105435581067366986587457811126562500 < (7959630644016909980238969613423227653281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7959630644016909980238969613423227653280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P03LogPositive.lo = N3.frac (1264092165441) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G004082P03LogPositive.hi = N3.frac (1264092165447) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G004082P03LogValue.lo = N3.frac (1264092165441) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G004082P03LogValue.hi = N3.frac (1264092165447) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1264092165441 : Int) * 1099511627776 = (1264092165441 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G004082P03LogPositive.lo = q11EdgeS002G004082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1264092165447 : Int) * 1099511627776 = (1264092165447 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G004082P03LogPositive.hi = q11EdgeS002G004082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P03AtanMagnitude : Rat := ((88906734518091546159 : Rat) / 7431231482500000000)
def q11EdgeS002G004082P03AtanReduced : Rat := ((7431231482500000000 : Rat) / 88906734518091546159)
def q11EdgeS002G004082P03AtanRatio : Rat := ((7431231482500000000 : Rat) / 88906734518091546159)
def q11EdgeS002G004082P03AtanDown : Rat := ((91902210423 : Rat) / 1099511627776)
def q11EdgeS002G004082P03AtanUp : Rat := ((11487776303 : Rat) / 137438953472)
def q11EdgeS002G004082P03AtanIndex : Nat := 0
theorem q11EdgeS002G004082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P03AtanArgument = q11EdgeS002G004082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P03AtanArgument = N3.frac (88906734518091546159) (7431231482500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7431231482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7431231482499999999 rfl
  have hInt5 : (0 : Int) * 7431231482500000000 ≤ (88906734518091546159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88906734518091546159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P03AtanMagnitude = N3.frac (88906734518091546159) (7431231482500000000) := rfl
  have hInt8 : (7431231482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7431231482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88906734518091546159 : Int) * 7431231482500000000 = (88906734518091546159 : Int) * 7431231482500000000 := rfl
  have hBridge11 : q11EdgeS002G004082P03AtanArgument = q11EdgeS002G004082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P03AtanMagnitude = q11EdgeS002G004082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P03AtanMagnitude = N3.frac (88906734518091546159) (7431231482500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7431231482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7431231482499999999 rfl
  have hInt5 : (1 : Int) * 7431231482500000000 < (88906734518091546159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81475503035591546158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7431231482500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7431231482500000000 * (88906734518091546159 : Int) = (7431231482500000000 : Int) * 1 * (88906734518091546159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P03AtanMagnitude) = N3.frac (7431231482500000000) (88906734518091546159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P03AtanReduced = N3.frac (7431231482500000000) (88906734518091546159) := rfl
  have hInt14 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7431231482500000000 : Int) * 88906734518091546159 = (7431231482500000000 : Int) * 88906734518091546159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P03AtanMagnitude) = q11EdgeS002G004082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P03AtanIndex_exact : atIdx q11EdgeS002G004082P03AtanReduced = q11EdgeS002G004082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P03AtanReduced = N3.frac (7431231482500000000) (88906734518091546159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (88906734518091546159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88906734518091546158 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7431231482500000000 : Int) * 8 < (1 : Int) * 88906734518091546159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29456882658091546158 rfl
  have hBridge13 : q11EdgeS002G004082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082P03AtanIndex]
theorem q11EdgeS002G004082P03AtanRatio_exact : (q11EdgeS002G004082P03AtanReduced - (q11EdgeS002G004082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P03AtanReduced * ((q11EdgeS002G004082P03AtanIndex : Rat) / 4)) = q11EdgeS002G004082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P03AtanReduced = N3.frac (7431231482500000000) (88906734518091546159) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7431231482500000000 : Int) * 1 - (0 : Int) * 88906734518091546159) * (88906734518091546159 : Int) = (7431231482500000000 : Int) * 88906734518091546159 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082P03AtanReduced - ((q11EdgeS002G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7431231482500000000) (88906734518091546159) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7431231482500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88906734518091546159 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082P03AtanReduced * ((q11EdgeS002G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P03AtanReduced * ((q11EdgeS002G004082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7431231482500000000 : Int) * 1 * (88906734518091546159 : Int) = (7431231482500000000 : Int) * 88906734518091546159 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P03AtanReduced - ((q11EdgeS002G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P03AtanReduced * ((q11EdgeS002G004082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7431231482500000000) (88906734518091546159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P03AtanRatio = N3.frac (7431231482500000000) (88906734518091546159) := rfl
  have hInt35 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (88906734518091546159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7431231482500000000 : Int) * 88906734518091546159 = (7431231482500000000 : Int) * 88906734518091546159 := rfl
  have hBridge38 : ((q11EdgeS002G004082P03AtanReduced - ((q11EdgeS002G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P03AtanReduced * ((q11EdgeS002G004082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P03AtanDown_exact : rdn q11EdgeS002G004082P03AtanRatio = q11EdgeS002G004082P03AtanDown := by
  have hBridge1 : q11EdgeS002G004082P03AtanRatio = N3.frac (7431231482500000000) (88906734518091546159) := rfl
  have hInt2 : 0 < (88906734518091546159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91902210423 : Int) * 88906734518091546159 ≤ (7431231482500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385882438164584743 rfl
  have hInt4 : (7431231482500000000 : Int) * 1099511627776 < ((91902210423 : Int)+1) * 88906734518091546159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88520852079926961415 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P03AtanRatio) = N3.frac (91902210423) 1099511627776 := root129_rdn_cert (91902210423 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91902210423 : Int) * 1099511627776 = (91902210423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P03AtanRatio) = q11EdgeS002G004082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P03AtanUp_exact : rup q11EdgeS002G004082P03AtanRatio = q11EdgeS002G004082P03AtanUp := by
  have hBridge1 : q11EdgeS002G004082P03AtanRatio = N3.frac (7431231482500000000) (88906734518091546159) := rfl
  have hInt2 : 0 < (88906734518091546159 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91902210424 : Int)-1) * 88906734518091546159 < (7431231482500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385882438164584742 rfl
  have hInt4 : (7431231482500000000 : Int) * 1099511627776 ≤ (91902210424 : Int) * 88906734518091546159 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88520852079926961416 rfl
  have hBridge5 : (rup q11EdgeS002G004082P03AtanRatio) = N3.frac (91902210424) 1099511627776 := root129_rup_cert (91902210424 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P03AtanUp = N3.frac (11487776303) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91902210424 : Int) * 137438953472 = (11487776303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P03AtanRatio) = q11EdgeS002G004082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P03AtanH0 : Rat := ((991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G004082P03AtanH1 : Rat := ((818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G004082P03AtanH2 : Rat := ((135371979347051553317384467342107632755379200470663129314841057583559590157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G004082P03AtanH3 : Rat := ((15989659940210373803000473827341154661198234212711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G004082P03AtanH4 : Rat := ((13222169869235220593217575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G004082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P03AtanP1 : Rat := ((8446016280633369838929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G004082P03AtanP2 : Rat := ((71335191012723942342111780881104947403867041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G004082P03AtanP3 : Rat := ((602498184675557662608955842652370351831983545478159764469901839089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G004082P03AtanP4 : Rat := ((5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G004082P03AtanP5 : Rat := ((42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G004082P03AtanP6 : Rat := ((363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G004082P03AtanH6_exact : hsum (-q11EdgeS002G004082P03AtanDown ^ 2) 6 0 = q11EdgeS002G004082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge8 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (-8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P03AtanH5_exact : hsum (-q11EdgeS002G004082P03AtanDown ^ 2) 5 1 = q11EdgeS002G004082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge8 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (-8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8446016280633369838929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH6)) = q11EdgeS002G004082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P03AtanDown ^ 2) 5 0 q11EdgeS002G004082P03AtanH6 q11EdgeS002G004082P03AtanH5 q11EdgeS002G004082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f1b9e86b7234041 : q11EdgeS002G004082P03AtanH4 = N3.frac (13222169869235220593217575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanH4_exact : hsum (-q11EdgeS002G004082P03AtanDown ^ 2) 4 2 = q11EdgeS002G004082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge8 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (-8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P03AtanH4 = N3.frac (13222169869235220593217575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f1b9e86b7234041
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8446016280633369838929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8446016280633369838929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH5) = N3.frac (-8446016280633369838929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8446016280633369838929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13222169869235220593217575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH5)) = N3.frac (13222169869235220593217575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13222169869235220593217575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13222169869235220593217575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH5)) = q11EdgeS002G004082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P03AtanDown ^ 2) 4 1 q11EdgeS002G004082P03AtanH5 q11EdgeS002G004082P03AtanH4 q11EdgeS002G004082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_69740d2673b2d12e : q11EdgeS002G004082P03AtanH3 = N3.frac (15989659940210373803000473827341154661198234212711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanH3_exact : hsum (-q11EdgeS002G004082P03AtanDown ^ 2) 3 3 = q11EdgeS002G004082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge8 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (-8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P03AtanH3 = N3.frac (15989659940210373803000473827341154661198234212711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69740d2673b2d12e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P03AtanH4 = N3.frac (13222169869235220593217575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9f1b9e86b7234041
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8446016280633369838929 : Int) * (13222169869235220593217575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12408295775651185320008476076851222145289108575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH4) = N3.frac (-12408295775651185320008476076851222145289108575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12408295775651185320008476076851222145289108575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15989659940210373803000473827341154661198234212711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH4)) = N3.frac (15989659940210373803000473827341154661198234212711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15989659940210373803000473827341154661198234212711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15989659940210373803000473827341154661198234212711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH4)) = q11EdgeS002G004082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P03AtanDown ^ 2) 3 2 q11EdgeS002G004082P03AtanH4 q11EdgeS002G004082P03AtanH3 q11EdgeS002G004082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_57964d99a8e55b59 : q11EdgeS002G004082P03AtanH2 = N3.frac (135371979347051553317384467342107632755379200470663129314841057583559590157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanH2_exact : hsum (-q11EdgeS002G004082P03AtanDown ^ 2) 2 4 = q11EdgeS002G004082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge8 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (-8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P03AtanH2 = N3.frac (135371979347051553317384467342107632755379200470663129314841057583559590157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_57964d99a8e55b59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P03AtanH3 = N3.frac (15989659940210373803000473827341154661198234212711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69740d2673b2d12e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8446016280633369838929 : Int) * (15989659940210373803000473827341154661198234212711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-135048928176808012105888043019418592667411917751906092104523983194426519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH3) = N3.frac (-135048928176808012105888043019418592667411917751906092104523983194426519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-135048928176808012105888043019418592667411917751906092104523983194426519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135371979347051553317384467342107632755379200470663129314841057583559590157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH3)) = N3.frac (135371979347051553317384467342107632755379200470663129314841057583559590157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135371979347051553317384467342107632755379200470663129314841057583559590157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135371979347051553317384467342107632755379200470663129314841057583559590157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH3)) = q11EdgeS002G004082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P03AtanDown ^ 2) 2 3 q11EdgeS002G004082P03AtanH3 q11EdgeS002G004082P03AtanH2 q11EdgeS002G004082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec1cf7d5c0bca21b : q11EdgeS002G004082P03AtanH1 = N3.frac (818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanH1_exact : hsum (-q11EdgeS002G004082P03AtanDown ^ 2) 1 5 = q11EdgeS002G004082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge8 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (-8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P03AtanH1 = N3.frac (818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec1cf7d5c0bca21b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P03AtanH2 = N3.frac (135371979347051553317384467342107632755379200470663129314841057583559590157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_57964d99a8e55b59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8446016280633369838929 : Int) * (135371979347051553317384467342107632755379200470663129314841057583559590157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1143353941506761718072459175106260451460231156846260461249313525167121737587084907536212343821853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH2) = N3.frac (-1143353941506761718072459175106260451460231156846260461249313525167121737587084907536212343821853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1143353941506761718072459175106260451460231156846260461249313525167121737587084907536212343821853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH2)) = N3.frac (818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH2)) = q11EdgeS002G004082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P03AtanDown ^ 2) 1 4 q11EdgeS002G004082P03AtanH2 q11EdgeS002G004082P03AtanH1 q11EdgeS002G004082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_676ee206ee890151 : q11EdgeS002G004082P03AtanH0 = N3.frac (991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanH0_exact : hsum (-q11EdgeS002G004082P03AtanDown ^ 2) 0 6 = q11EdgeS002G004082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge8 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (-8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P03AtanH0 = N3.frac (991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_676ee206ee890151
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P03AtanH1 = N3.frac (818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec1cf7d5c0bca21b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8446016280633369838929 : Int) * (818924947005030096567865979349958782767660547636772535045863078436053229212785357036231766439116201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2305551145007101266427227986554627429214262225739412806513693553080410606164862612228866076083806977728136152037494796243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH1) = N3.frac (-2305551145007101266427227986554627429214262225739412806513693553080410606164862612228866076083806977728136152037494796243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2305551145007101266427227986554627429214262225739412806513693553080410606164862612228866076083806977728136152037494796243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH1)) = N3.frac (991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P03AtanDown ^ 2)) * q11EdgeS002G004082P03AtanH1)) = q11EdgeS002G004082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P03AtanDown ^ 2) 0 5 q11EdgeS002G004082P03AtanH1 q11EdgeS002G004082P03AtanH0 q11EdgeS002G004082P03AtanH1_exact hBridge33
theorem q11EdgeS002G004082P03AtanP0_exact : (q11EdgeS002G004082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0eeec9ff55ecbe76 : q11EdgeS002G004082P03AtanP1 = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanP1_exact : (q11EdgeS002G004082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P03AtanP1 = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0eeec9ff55ecbe76
  have hBridge2 : q11EdgeS002G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge10 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8446016280633369838929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P03AtanP0 * (q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8446016280633369838929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8446016280633369838929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P03AtanP0 * (q11EdgeS002G004082P03AtanDown ^ 2)) = q11EdgeS002G004082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03AtanDown ^ 2) 0 q11EdgeS002G004082P03AtanP0 q11EdgeS002G004082P03AtanP1 q11EdgeS002G004082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea0eb9f4d693a159 : q11EdgeS002G004082P03AtanP2 = N3.frac (71335191012723942342111780881104947403867041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanP2_exact : (q11EdgeS002G004082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P03AtanP2 = N3.frac (71335191012723942342111780881104947403867041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea0eb9f4d693a159
  have hBridge2 : q11EdgeS002G004082P03AtanP1 = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0eeec9ff55ecbe76
  have hBridge3 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge10 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8446016280633369838929 : Int) * (8446016280633369838929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71335191012723942342111780881104947403867041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P03AtanP1 * (q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (71335191012723942342111780881104947403867041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71335191012723942342111780881104947403867041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71335191012723942342111780881104947403867041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P03AtanP1 * (q11EdgeS002G004082P03AtanDown ^ 2)) = q11EdgeS002G004082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03AtanDown ^ 2) 1 q11EdgeS002G004082P03AtanP1 q11EdgeS002G004082P03AtanP2 q11EdgeS002G004082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_12449d87ddf80d63 : q11EdgeS002G004082P03AtanP3 = N3.frac (602498184675557662608955842652370351831983545478159764469901839089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanP3_exact : (q11EdgeS002G004082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P03AtanP3 = N3.frac (602498184675557662608955842652370351831983545478159764469901839089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_12449d87ddf80d63
  have hBridge2 : q11EdgeS002G004082P03AtanP2 = N3.frac (71335191012723942342111780881104947403867041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea0eb9f4d693a159
  have hBridge3 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge10 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71335191012723942342111780881104947403867041 : Int) * (8446016280633369838929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (602498184675557662608955842652370351831983545478159764469901839089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P03AtanP2 * (q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (602498184675557662608955842652370351831983545478159764469901839089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (602498184675557662608955842652370351831983545478159764469901839089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (602498184675557662608955842652370351831983545478159764469901839089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P03AtanP2 * (q11EdgeS002G004082P03AtanDown ^ 2)) = q11EdgeS002G004082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03AtanDown ^ 2) 2 q11EdgeS002G004082P03AtanP2 q11EdgeS002G004082P03AtanP3 q11EdgeS002G004082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_76eb6f2e843fb86a : q11EdgeS002G004082P03AtanP4 = N3.frac (5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanP4_exact : (q11EdgeS002G004082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P03AtanP4 = N3.frac (5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76eb6f2e843fb86a
  have hBridge2 : q11EdgeS002G004082P03AtanP3 = N3.frac (602498184675557662608955842652370351831983545478159764469901839089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_12449d87ddf80d63
  have hBridge3 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge10 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (602498184675557662608955842652370351831983545478159764469901839089 : Int) * (8446016280633369838929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P03AtanP3 * (q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P03AtanP3 * (q11EdgeS002G004082P03AtanDown ^ 2)) = q11EdgeS002G004082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03AtanDown ^ 2) 3 q11EdgeS002G004082P03AtanP3 q11EdgeS002G004082P03AtanP4 q11EdgeS002G004082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44b051b4a0d1c31a : q11EdgeS002G004082P03AtanP5 = N3.frac (42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanP5_exact : (q11EdgeS002G004082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P03AtanP5 = N3.frac (42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44b051b4a0d1c31a
  have hBridge2 : q11EdgeS002G004082P03AtanP4 = N3.frac (5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76eb6f2e843fb86a
  have hBridge3 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge10 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5088709476821810714656961173732924460135866127680536233423836899257264673812240806095681 : Int) * (8446016280633369838929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P03AtanP4 * (q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P03AtanP4 * (q11EdgeS002G004082P03AtanDown ^ 2)) = q11EdgeS002G004082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03AtanDown ^ 2) 4 q11EdgeS002G004082P03AtanP4 q11EdgeS002G004082P03AtanP5 q11EdgeS002G004082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08a5d0d97c2d26f5 : q11EdgeS002G004082P03AtanP6 = N3.frac (363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanP6_exact : (q11EdgeS002G004082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P03AtanP6 = N3.frac (363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08a5d0d97c2d26f5
  have hBridge2 : q11EdgeS002G004082P03AtanP5 = N3.frac (42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44b051b4a0d1c31a
  have hBridge3 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91902210423 : Int) * (91902210423 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8446016280633369838929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P03AtanDown ^ 2) = (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanDown) := pow_two q11EdgeS002G004082P03AtanDown
  have hBridge10 : (q11EdgeS002G004082P03AtanDown ^ 2) = N3.frac (8446016280633369838929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42979323088650331056762234799852594240413565477270745477372534773723581266358816037750025647432062596332565649 : Int) * (8446016280633369838929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P03AtanP5 * (q11EdgeS002G004082P03AtanDown ^ 2)) = N3.frac (363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P03AtanP5 * (q11EdgeS002G004082P03AtanDown ^ 2)) = q11EdgeS002G004082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P03AtanDown ^ 2) 5 q11EdgeS002G004082P03AtanP5 q11EdgeS002G004082P03AtanP6 q11EdgeS002G004082P03AtanP5_exact hBridge19
def q11EdgeS002G004082P03AtanSeries : QI := ⟨((1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Rat) / (5005 * 2 ^ 520)), ((1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G004082P03AtanShifted : QI := ⟨((1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Rat) / (5005 * 2 ^ 520)), ((1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G004082P03AtanPositive : QI := ⟨((487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173 : Rat) / (95462799072265625 * 2 ^ 520)), ((487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G004082P03AtanValue : QI := ⟨((817709872175 : Rat) / 549755813888), ((51106867011 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_81f828eac5b83e70 : q11EdgeS002G004082P03AtanSeries.lo = N3.frac (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a22bc75be7e1bd27 : q11EdgeS002G004082P03AtanSeries.hi = N3.frac (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanSeries_exact : atser q11EdgeS002G004082P03AtanRatio = q11EdgeS002G004082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P03AtanRatio q11EdgeS002G004082P03AtanDown q11EdgeS002G004082P03AtanUp q11EdgeS002G004082P03AtanH0 q11EdgeS002G004082P03AtanP6 q11EdgeS002G004082P03AtanSeries
    q11EdgeS002G004082P03AtanDown_exact q11EdgeS002G004082P03AtanUp_exact q11EdgeS002G004082P03AtanH0_exact q11EdgeS002G004082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P03AtanDown = N3.frac (91902210423) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P03AtanUp = N3.frac (11487776303) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G004082P03AtanH0 = N3.frac (991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_676ee206ee890151
  have hBridge7 : q11EdgeS002G004082P03AtanP6 = N3.frac (363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_08a5d0d97c2d26f5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91902210423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91902210423 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (91902210423 : Int) * (991860651918452705751101653234604944187722468013511639633290158715068923870318997320184594936769258125094585057470290153517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (91154186342903599200511446399629842166016241068502633512738378722047331542478224055853977749081988740010045012729506153759384307507691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanH0) = N3.frac (91154186342903599200511446399629842166016241068502633512738378722047331542478224055853977749081988740010045012729506153759384307507691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91902210423 : Int) * (363004062537342386274739350178161575566199924120868219338310367397262681159331332704604536348777616610483582194732168371224448349921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (33360875739710691278618042849551687656978120793042664379082717209825673758110025728195587800525712640569082198647091899779334430416534877426583 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanP6) = N3.frac (33360875739710691278618042849551687656978120793042664379082717209825673758110025728195587800525712640569082198647091899779334430416534877426583) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (33360875739710691278618042849551687656978120793042664379082717209825673758110025728195587800525712640569082198647091899779334430416534877426583 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (33360875739710691278618042849551687656978120793042664379082717209825673758110025728195587800525712640569082198647091899779334430416534877426583 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanP6) / (13 : Rat)) = N3.frac (33360875739710691278618042849551687656978120793042664379082717209825673758110025728195587800525712640569082198647091899779334430416534877426583) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((91154186342903599200511446399629842166016241068502633512738378722047331542478224055853977749081988740010045012729506153759384307507691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (33360875739710691278618042849551687656978120793042664379082717209825673758110025728195587800525712640569082198647091899779334430416534877426583 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanH0) - ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanP6) / (13 : Rat))) = N3.frac (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((91154186342903599200511446399629842166016241068502633512738378722047331542478224055853977749081988740010045012729506153759384307507691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (33360875739710691278618042849551687656978120793042664379082717209825673758110025728195587800525712640569082198647091899779334430416534877426583 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1432582442666704664655372023094862810745803768609681868795393879378618425090735682862065336820331025137145632607808270156281988163034844947436401545233016829463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanH0) + ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanP6) / (13 : Rat))) = N3.frac (1432582442666704664655372023094862810745803768609681868795393879378618425090735682862065336820331025137145632607808270156281988163034844947436401545233016829463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11487776303 : Int) * 1099511627776 - (91902210423 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G004082P03AtanUp - q11EdgeS002G004082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1432582442666704664655372023094862810745803768609681868795393879378618425090735682862065336820331025137145632607808270156281988163034844947436401545233016829463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanH0) + ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P03AtanUp - q11EdgeS002G004082P03AtanDown)) = N3.frac (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082P03AtanSeries.lo = N3.frac (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81f828eac5b83e70
  have hBridge52 : q11EdgeS002G004082P03AtanSeries.hi = N3.frac (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a22bc75be7e1bd27
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanH0) - ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanP6) / (13 : Rat))) = q11EdgeS002G004082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanH0) + ((q11EdgeS002G004082P03AtanDown * q11EdgeS002G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P03AtanUp - q11EdgeS002G004082P03AtanDown)) = q11EdgeS002G004082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3cae721fa6471540 : q11EdgeS002G004082P03AtanShifted.lo = N3.frac (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5686a418ad9b2a4c : q11EdgeS002G004082P03AtanShifted.hi = N3.frac (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanShifted_exact : atanS q11EdgeS002G004082P03AtanReduced = q11EdgeS002G004082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P03AtanReduced q11EdgeS002G004082P03AtanRatio q11EdgeS002G004082P03AtanIndex q11EdgeS002G004082P03AtanSeries q11EdgeS002G004082P03AtanShifted
    q11EdgeS002G004082P03AtanIndex_exact q11EdgeS002G004082P03AtanRatio_exact q11EdgeS002G004082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P03AtanSeries.lo = N3.frac (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81f828eac5b83e70
  have hBridge5 : q11EdgeS002G004082P03AtanSeries.hi = N3.frac (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a22bc75be7e1bd27
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082P03AtanSeries.lo) = N3.frac (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082P03AtanSeries.hi) = N3.frac (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082P03AtanShifted.lo = N3.frac (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cae721fa6471540
  have hBridge17 : q11EdgeS002G004082P03AtanShifted.hi = N3.frac (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5686a418ad9b2a4c
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082P03AtanSeries.lo) = q11EdgeS002G004082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082P03AtanSeries.hi) = q11EdgeS002G004082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_18837bf9d3d0b66a : q11EdgeS002G004082P03AtanPositive.lo = N3.frac (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2593edb2aef19e1 : q11EdgeS002G004082P03AtanPositive.hi = N3.frac (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P03AtanPositive_exact : atanP q11EdgeS002G004082P03AtanMagnitude = q11EdgeS002G004082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P03AtanMagnitude q11EdgeS002G004082P03AtanReduced q11EdgeS002G004082P03AtanShifted q11EdgeS002G004082P03AtanPositive
    q11EdgeS002G004082P03AtanReduced_exact q11EdgeS002G004082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P03AtanMagnitude = N3.frac (88906734518091546159) (7431231482500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7431231482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7431231482499999999 rfl
  have hInt7 : (1 : Int) * 7431231482500000000 < (88906734518091546159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81475503035591546158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P03AtanShifted.lo = N3.frac (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cae721fa6471540
  have hBridge24 : q11EdgeS002G004082P03AtanShifted.hi = N3.frac (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5686a418ad9b2a4c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1432582442682329016149703564212927704880918565969953602499432059988668505673660668414858263749033157182978409923463203946544628310626562065711239413190999160343 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P03AtanShifted.hi) = N3.frac (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1432582442666678976781052445862578274852809613810185995642383236527046531398484117093271592100520314534539227809075031962989029902272014859924980813377398360553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P03AtanShifted.lo) = N3.frac (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P03AtanPositive.lo = N3.frac (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18837bf9d3d0b66a
  have hBridge46 : q11EdgeS002G004082P03AtanPositive.hi = N3.frac (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2593edb2aef19e1
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P03AtanShifted.hi) = q11EdgeS002G004082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P03AtanShifted.lo) = q11EdgeS002G004082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P03AtanValue_exact : atanI q11EdgeS002G004082P03AtanArgument = q11EdgeS002G004082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P03AtanArgument q11EdgeS002G004082P03AtanMagnitude q11EdgeS002G004082P03AtanPositive q11EdgeS002G004082P03AtanValue
    q11EdgeS002G004082P03AtanMagnitude_exact q11EdgeS002G004082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P03AtanArgument = N3.frac (88906734518091546159) (7431231482500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7431231482500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7431231482499999999 rfl
  have hInt7 : (0 : Int) * 7431231482500000000 ≤ (88906734518091546159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88906734518091546159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P03AtanPositive.lo = N3.frac (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18837bf9d3d0b66a
  have hBridge10 : q11EdgeS002G004082P03AtanPositive.hi = N3.frac (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2593edb2aef19e1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1635419744350 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76695407308052028547195483257936519698187376650408098304269263403135495976135062891700476085339118345295994871956126003747913961502990914131327874997057528901416527748661248 rfl
  have hInt13 : (487372835664708835057334949581166439437451049654823421480692765701786985396492918194926561839659526358875975514865619294323610609909484350722824294500907144035554317751031173 : Int) * 1099511627776 < ((1635419744350 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250970992542351772641124805394506155438698492158502687123008202543287497043972860052114860156483887785507762209212637104274733418740136930506857736699480071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P03AtanPositive.lo) = N3.frac (1635419744350) 1099511627776 := root129_rdn_cert (1635419744350 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1635419744352 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77234122879467612200691105105920915436378206687660581246953683301605583801488223458968932977855279426023973510191598646162586805683090749275985303591510207319828135344603135 rfl
  have hInt17 : (487372835665007335870905866692996839600850173531552881996442365781412402785603955932861547586630199233338536352004074153155188263882881633170176655696663203786966376180607611 : Int) * 1099511627776 ≤ (1635419744352 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 250432276970936188987629183546521759700507662121250204180323782644817409218619699484846403263967726704779783570977164461860060574560037095362200308105027392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G004082P03AtanPositive.hi) = N3.frac (1635419744352) 1099511627776 := root129_rup_cert (1635419744352 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P03AtanValue.lo = N3.frac (817709872175) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G004082P03AtanValue.hi = N3.frac (51106867011) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635419744350 : Int) * 549755813888 = (817709872175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P03AtanPositive.lo) = q11EdgeS002G004082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635419744352 : Int) * 34359738368 = (51106867011 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P03AtanPositive.hi) = q11EdgeS002G004082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P03 : EV := ⟨⟨((-146421503137 : Rat) / 274877906944), ((-292843006271 : Rat) / 549755813888)⟩, ⟨((1264092165441 : Rat) / 2199023255552), ((1264092165447 : Rat) / 2199023255552)⟩, ⟨((817709872175 : Rat) / 549755813888), ((51106867011 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G004082P03AtU_exact : edge q11EdgeS002G004082P03U q11EdgeS002G004082Y = q11EdgeS002G004082P03 := by
  refine q11Edge082_exact q11EdgeS002G004082P03U q11EdgeS002G004082Y q11EdgeS002G004082P03LogArgument q11EdgeS002G004082P03AtanArgument q11EdgeS002G004082P03LogValue q11EdgeS002G004082P03AtanValue q11EdgeS002G004082P03
    q11EdgeS002G004082P03LogArgument_exact q11EdgeS002G004082P03AtanArgument_exact q11EdgeS002G004082P03LogValue_exact q11EdgeS002G004082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P03U = N3.frac (88906734518091546159) (50210610786775611250) := rfl
  have hBridge5 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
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
  have hInt17 : 0 < (50210610786775611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50210610786775611249 rfl
  have hInt18 : (0 : Int) * 50210610786775611250 ≤ (88906734518091546159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88906734518091546159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P03LogValue.lo = N3.frac (1264092165441) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G004082P03LogValue.hi = N3.frac (1264092165447) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1264092165441 : Int) * (2199023255552 : Int) = (1264092165441 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.lo) = N3.frac (1264092165441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1264092165447 : Int) * (2199023255552 : Int) = (1264092165447 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.hi) = N3.frac (1264092165447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P03AtanValue.lo = N3.frac (817709872175) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G004082P03AtanValue.hi = N3.frac (51106867011) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1264092165441 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934931090111 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.lo) - (1 : Rat)) = N3.frac (-934931090111) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50210610786775611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88906734518091546159 : Int) * (-934931090111 : Int) * (110414300795589672759889756160000 : Int) = (-83121670221208601501727344933649 : Int) * 50210610786775611250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.lo) - (1 : Rat))) = N3.frac (-83121670221208601501727344933649) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (817709872175 : Int) * (172522344993108863687327744 : Int) = (37978695910361942183984375 : Int) * 40168488629420489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P03AtanValue.lo) = N3.frac (37978695910361942183984375) (172522344993108863687327744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-83121670221208601501727344933649 : Int) * 172522344993108863687327744 + (37978695910361942183984375 : Int) * 110414300795589672759889756160000) * (110414300795589672759889756160000 : Int) = (-58815304838576958503977344933649 : Int) * 110414300795589672759889756160000 * 172522344993108863687327744 := rfl
  have hBridge57 : ((q11EdgeS002G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P03AtanValue.lo)) = N3.frac (-58815304838576958503977344933649) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1264092165447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934931090105 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.hi) - (1 : Rat)) = N3.frac (-934931090105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50210610786775611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22082860159117934551977951232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (88906734518091546159 : Int) * (-934931090105 : Int) * (22082860159117934551977951232000 : Int) = (-16624334044135032218923759131339 : Int) * 50210610786775611250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.hi) - (1 : Rat))) = N3.frac (-16624334044135032218923759131339) (22082860159117934551977951232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10782646562069303980457984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (51106867011 : Int) * (10782646562069303980457984 : Int) = (2373668494400524211296875 : Int) * 40168488629420489 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P03AtanValue.hi) = N3.frac (2373668494400524211296875) (10782646562069303980457984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22082860159117934551977951232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10782646562069303980457984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22082860159117934551977951232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16624334044135032218923759131339 : Int) * 10782646562069303980457984 + (2373668494400524211296875 : Int) * 22082860159117934551977951232000) * (22082860159117934551977951232000 : Int) = (-11763060967602758634187759131339 : Int) * 22082860159117934551977951232000 * 10782646562069303980457984 := rfl
  have hBridge77 : ((q11EdgeS002G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P03AtanValue.hi)) = N3.frac (-11763060967602758634187759131339) (22082860159117934551977951232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110414300795589672759889756160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-585686012548 : Int) * 110414300795589672759889756160000 ≤ (-58815304838576958503977344933649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38978898952669219199381590245376 rfl
  have hInt80 : (-58815304838576958503977344933649 : Int) * 1099511627776 < ((-585686012548 : Int)+1) * 110414300795589672759889756160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71435401842920453560508165914623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P03AtanValue.lo))) = N3.frac (-585686012548) 1099511627776 := root129_rdn_cert (-585686012548 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22082860159117934551977951232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-585686012542 : Int)-1) * 22082860159117934551977951232000 < (-11763060967602758634187759131339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21222845402189864612242638503935 rfl
  have hInt84 : (-11763060967602758634187759131339 : Int) * 1099511627776 ≤ (-585686012542 : Int) * 22082860159117934551977951232000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 860014756928069939735312728064 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P03AtanValue.hi))) = N3.frac (-585686012542) 1099511627776 := root129_rup_cert (-585686012542 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P03.g.lo = N3.frac (-146421503137) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-585686012548 : Int) * 274877906944 = (-146421503137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P03AtanValue.lo))) = q11EdgeS002G004082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P03.g.hi = N3.frac (-292843006271) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-585686012542 : Int) * 549755813888 = (-292843006271 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P03AtanValue.hi))) = q11EdgeS002G004082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P03.l.lo = N3.frac (1264092165441) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1264092165441 : Int) * 2199023255552 = (1264092165441 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.lo) = q11EdgeS002G004082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P03.l.hi = N3.frac (1264092165447) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1264092165447 : Int) * 2199023255552 = (1264092165447 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P03LogValue.hi) = q11EdgeS002G004082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P03.a.lo = N3.frac (817709872175) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (817709872175 : Int) * 549755813888 = (817709872175 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G004082P03AtanValue.lo = q11EdgeS002G004082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P03.a.hi = N3.frac (51106867011) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (51106867011 : Int) * 34359738368 = (51106867011 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G004082P03AtanValue.hi = q11EdgeS002G004082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P03_exact : edge (q11EdgeS002G004082X - pinnedEdge 3) q11EdgeS002G004082Y = q11EdgeS002G004082P03 := by
  rw [q11EdgeS002G004082P03U_exact]
  exact q11EdgeS002G004082P03AtU_exact

end Li2Lean.P0.Q11Data
end
