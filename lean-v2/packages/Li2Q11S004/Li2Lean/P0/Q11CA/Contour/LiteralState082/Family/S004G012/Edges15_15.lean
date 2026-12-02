/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082E2U : Rat := ((834372777562375519121 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082E2LogArgument : Rat := ((15300579655463212673750376962540614236612641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082E2AtanArgument : Rat := ((834372777562375519121 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082E2U_exact : q11EdgeS004G012082X - 2 = q11EdgeS004G012082E2U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 1 - (2 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (834372777562375519121 : Int) * 5556984104937970645000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082X - (2 : Rat)) = N3.frac (834372777562375519121) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082E2U = N3.frac (834372777562375519121) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (834372777562375519121 : Int) * 5556984104937970645000 = (834372777562375519121 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X - (2 : Rat)) = q11EdgeS004G012082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082E2LogArgument_exact : q11EdgeS004G012082E2U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082E2LogArgument := by
  have hBridge1 : q11EdgeS004G012082E2U = N3.frac (834372777562375519121) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (834372777562375519121 : Int) * (834372777562375519121 : Int) * (30880072342533258745447043090881716025000000 : Int) = (696177931937153376527876962540614236612641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082E2U * q11EdgeS004G012082E2U) = N3.frac (696177931937153376527876962540614236612641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2U ^ 2) = (q11EdgeS004G012082E2U * q11EdgeS004G012082E2U) := pow_two q11EdgeS004G012082E2U
  have hBridge8 : (q11EdgeS004G012082E2U ^ 2) = N3.frac (696177931937153376527876962540614236612641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((696177931937153376527876962540614236612641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (15300579655463212673750376962540614236612641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082E2U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (15300579655463212673750376962540614236612641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082E2LogArgument = N3.frac (15300579655463212673750376962540614236612641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15300579655463212673750376962540614236612641 : Int) * 30880072342533258745447043090881716025000000 = (15300579655463212673750376962540614236612641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082E2U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082E2AtanArgument_exact : q11EdgeS004G012082E2U / q11EdgeS004G012082Y = q11EdgeS004G012082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G012082E2U = N3.frac (834372777562375519121) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (834372777562375519121 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (834372777562375519121 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082E2U / q11EdgeS004G012082Y) = N3.frac (834372777562375519121) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082E2AtanArgument = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (834372777562375519121 : Int) * 3821570583350000000000 = (834372777562375519121 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082E2U / q11EdgeS004G012082Y) = q11EdgeS004G012082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082E2LogK : Int := -1
def q11EdgeS004G012082E2LogDown : Rat := ((68098793035 : Rat) / 68719476736)
def q11EdgeS004G012082E2LogUp : Rat := ((1089580688561 : Rat) / 1099511627776)
def q11EdgeS004G012082E2LogY : Rat := ((-620683701 : Rat) / 136818269771)
theorem q11EdgeS004G012082E2LogK_exact : logRed q11EdgeS004G012082E2LogArgument = q11EdgeS004G012082E2LogK := by
  have hBridge1 : q11EdgeS004G012082E2LogArgument = N3.frac (15300579655463212673750376962540614236612641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10945715771502169103079879224930379951172961 : Int) * 15300579655463212673750376962540614236612641 + (-5423426285736154773753820155221348825956614 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082E2LogArgument.num = (15300579655463212673750376962540614236612641 : Int) ∧ q11EdgeS004G012082E2LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (10945715771502169103079879224930379951172961) (-5423426285736154773753820155221348825956614) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15300579655463212673750376962540614236612641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15300579655463212673750376962540614236612641 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15300579655463212673750376962540614236612641 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15440036171266629372723521545440858012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15300579655463212673750376962540614236612641 : Int) * 2 * (15440036171266629372723521545440858012500000 : Int) = (15300579655463212673750376962540614236612641 : Int) * 30880072342533258745447043090881716025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G012082E2LogArgument / pow2z (-1 : Int)) = N3.frac (15300579655463212673750376962540614236612641) (15440036171266629372723521545440858012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (15440036171266629372723521545440858012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15440036171266629372723521545440858012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (15300579655463212673750376962540614236612641 : Int) * 3 ≤ (4 : Int) * 15440036171266629372723521545440858012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15858405718676879469642955294141589340162077 rfl
  have hBridge43 : (q11EdgeS004G012082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (15440036171266629372723521545440858012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15440036171266629372723521545440858012499999 rfl
  have hInt46 : (2 : Int) * 15440036171266629372723521545440858012500000 ≤ (15300579655463212673750376962540614236612641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15021666623856379275804087796740126684837923 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G012082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15300579655463212673750376962540614236612641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G012082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G012082E2LogDown_exact : rdn (q11EdgeS004G012082E2LogArgument / pow2z q11EdgeS004G012082E2LogK) = q11EdgeS004G012082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G012082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G012082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G012082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G012082E2LogArgument = N3.frac (15300579655463212673750376962540614236612641) (30880072342533258745447043090881716025000000) := rfl
  have hInt11 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15440036171266629372723521545440858012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15300579655463212673750376962540614236612641 : Int) * 2 * (15440036171266629372723521545440858012500000 : Int) = (15300579655463212673750376962540614236612641 : Int) * 30880072342533258745447043090881716025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082E2LogArgument / pow2z q11EdgeS004G012082E2LogK) = N3.frac (15300579655463212673750376962540614236612641) (15440036171266629372723521545440858012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (15440036171266629372723521545440858012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1089580688560 : Int) * 15440036171266629372723521545440858012500000 ≤ (15300579655463212673750376962540614236612641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14706098919334712787195933791901435288316416 rfl
  have hInt19 : (15300579655463212673750376962540614236612641 : Int) * 1099511627776 < ((1089580688560 : Int)+1) * 15440036171266629372723521545440858012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733937251931916585527587753539422724183583 rfl
  have hBridge20 : (rdn (q11EdgeS004G012082E2LogArgument / pow2z q11EdgeS004G012082E2LogK)) = N3.frac (1089580688560) 1099511627776 := root129_rdn_cert (1089580688560 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G012082E2LogDown = N3.frac (68098793035) (68719476736) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1089580688560 : Int) * 68719476736 = (68098793035 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G012082E2LogArgument / pow2z q11EdgeS004G012082E2LogK)) = q11EdgeS004G012082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G012082E2LogUp_exact : rup (q11EdgeS004G012082E2LogArgument / pow2z q11EdgeS004G012082E2LogK) = q11EdgeS004G012082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G012082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G012082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G012082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G012082E2LogArgument = N3.frac (15300579655463212673750376962540614236612641) (30880072342533258745447043090881716025000000) := rfl
  have hInt18 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15440036171266629372723521545440858012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15300579655463212673750376962540614236612641 : Int) * 2 * (15440036171266629372723521545440858012500000 : Int) = (15300579655463212673750376962540614236612641 : Int) * 30880072342533258745447043090881716025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G012082E2LogArgument / pow2z q11EdgeS004G012082E2LogK) = N3.frac (15300579655463212673750376962540614236612641) (15440036171266629372723521545440858012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (15440036171266629372723521545440858012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1089580688561 : Int)-1) * 15440036171266629372723521545440858012500000 < (15300579655463212673750376962540614236612641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14706098919334712787195933791901435288316415 rfl
  have hInt26 : (15300579655463212673750376962540614236612641 : Int) * 1099511627776 ≤ (1089580688561 : Int) * 15440036171266629372723521545440858012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 733937251931916585527587753539422724183584 rfl
  have hBridge27 : (rup (q11EdgeS004G012082E2LogArgument / pow2z q11EdgeS004G012082E2LogK)) = N3.frac (1089580688561) 1099511627776 := root129_rup_cert (1089580688561 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G012082E2LogUp = N3.frac (1089580688561) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1089580688561 : Int) * 1099511627776 = (1089580688561 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G012082E2LogArgument / pow2z q11EdgeS004G012082E2LogK)) = q11EdgeS004G012082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G012082E2LogY_exact : logCoordinate q11EdgeS004G012082E2LogDown = q11EdgeS004G012082E2LogY := by
  have hBridge1 : q11EdgeS004G012082E2LogDown = N3.frac (68098793035) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((68098793035 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-620683701 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082E2LogDown - (1 : Rat)) = N3.frac (-620683701) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((68098793035 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (136818269771 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082E2LogDown + (1 : Rat)) = N3.frac (136818269771) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-620683701 : Int) * 68719476736 * (136818269771 : Int) = (-620683701 : Int) * 68719476736 * (136818269771 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082E2LogDown - (1 : Rat)) / (q11EdgeS004G012082E2LogDown + (1 : Rat))) = N3.frac (-620683701) (136818269771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082E2LogDown = ((q11EdgeS004G012082E2LogDown - (1 : Rat)) / (q11EdgeS004G012082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082E2LogDown = N3.frac (-620683701) (136818269771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt23 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-620683701 : Int) * 136818269771 = (-620683701 : Int) * 136818269771 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082E2LogDown = q11EdgeS004G012082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082E2LogH0 : Rat := ((80447390858863338916387615594706196775508546432567510327883240518834908776886449228688439933887112934409438275332 : Rat) / 80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035)
def q11EdgeS004G012082E2LogH1 : Rat := ((4297601660545598369900225329112075523156128450962972159039853610377602738669160367313731491 : Rat) / 12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905)
def q11EdgeS004G012082E2LogH2 : Rat := ((45916522373940176641270263003413737176227853999649594418068024133152 : Rat) / 229579236945537481640096909703974471256348106748272497941496019774235)
def q11EdgeS004G012082E2LogH3 : Rat := ((350415515691022561554344437044497827582454261 : Rat) / 2452869346269998011619701105495018929037569367)
def q11EdgeS004G012082E2LogH4 : Rat := ((18719554146249239984860 : Rat) / 168473150488171191531969)
def q11EdgeS004G012082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082E2LogP1 : Rat := ((385248256687057401 : Rat) / 18719238943130132392441)
def q11EdgeS004G012082E2LogP2 : Rat := ((148416219280416867486333184268874801 : Rat) / 350409906609999715945671586499288418433938481)
def q11EdgeS004G012082E2LogP3 : Rat := ((57177089741864635037142266246232132771424261969452201 : Rat) / 6559406769872499475431340277256413464467088764236357084042743422121)
def q11EdgeS004G012082E2LogP4 : Rat := ((22027374145492783510924830337681099635737918744440266207686426612789601 : Rat) / 122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361)
def q11EdgeS004G012082E2LogP5 : Rat := ((8486007488944655539426215537959203757003397151917463422391242147850343571746312622887001 : Rat) / 2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201)
def q11EdgeS004G012082E2LogP6 : Rat := ((3269219591349242077305540044437313725310273916167759434787231972633731045279792603759081402334492023744401 : Rat) / 43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641)
theorem q11EdgeS004G012082E2LogH6_exact : hsum (q11EdgeS004G012082E2LogY ^ 2) 6 0 = q11EdgeS004G012082E2LogH6 := by
  have hBridge1 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt2 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge6 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge8 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082E2LogH5_exact : hsum (q11EdgeS004G012082E2LogY ^ 2) 5 1 = q11EdgeS004G012082E2LogH5 := by
  have hBridge1 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt2 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge6 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge8 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (385248256687057401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18719238943130132392441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH6)) = q11EdgeS004G012082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 5 0 q11EdgeS004G012082E2LogH6 q11EdgeS004G012082E2LogH5 q11EdgeS004G012082E2LogH6_exact hBridge32
theorem q11EdgeS004G012082E2LogH4_exact : hsum (q11EdgeS004G012082E2LogY ^ 2) 4 2 = q11EdgeS004G012082E2LogH4 := by
  have hBridge1 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt2 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge6 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge8 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E2LogH4 = N3.frac (18719554146249239984860) (168473150488171191531969) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (385248256687057401 : Int) * (1 : Int) * (18719238943130132392441 : Int) = (35022568789732491 : Int) * 18719238943130132392441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH5) = N3.frac (35022568789732491) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168473150488171191531969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18719238943130132392441 + (35022568789732491 : Int) * 9) * (168473150488171191531969 : Int) = (18719554146249239984860 : Int) * 9 * 18719238943130132392441 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH5)) = N3.frac (18719554146249239984860) (168473150488171191531969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168473150488171191531969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168473150488171191531969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18719554146249239984860 : Int) * 168473150488171191531969 = (18719554146249239984860 : Int) * 168473150488171191531969 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH5)) = q11EdgeS004G012082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 4 1 q11EdgeS004G012082E2LogH5 q11EdgeS004G012082E2LogH4 q11EdgeS004G012082E2LogH5_exact hBridge32
theorem q11EdgeS004G012082E2LogH3_exact : hsum (q11EdgeS004G012082E2LogY ^ 2) 3 3 = q11EdgeS004G012082E2LogH3 := by
  have hBridge1 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt2 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge6 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge8 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E2LogH3 = N3.frac (350415515691022561554344437044497827582454261) (2452869346269998011619701105495018929037569367) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E2LogH4 = N3.frac (18719554146249239984860) (168473150488171191531969) := rfl
  have hInt19 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168473150488171191531969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350409906609999715945671586499288418433938481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (385248256687057401 : Int) * (18719554146249239984860 : Int) * (350409906609999715945671586499288418433938481 : Int) = (801297288977944096121506458487021216540 : Int) * 18719238943130132392441 * 168473150488171191531969 := rfl
  have hBridge23 : ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH4) = N3.frac (801297288977944096121506458487021216540) (350409906609999715945671586499288418433938481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350409906609999715945671586499288418433938481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2452869346269998011619701105495018929037569367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350409906609999715945671586499288418433938481 + (801297288977944096121506458487021216540 : Int) * 7) * (2452869346269998011619701105495018929037569367 : Int) = (350415515691022561554344437044497827582454261 : Int) * 7 * 350409906609999715945671586499288418433938481 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH4)) = N3.frac (350415515691022561554344437044497827582454261) (2452869346269998011619701105495018929037569367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2452869346269998011619701105495018929037569367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2452869346269998011619701105495018929037569367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350415515691022561554344437044497827582454261 : Int) * 2452869346269998011619701105495018929037569367 = (350415515691022561554344437044497827582454261 : Int) * 2452869346269998011619701105495018929037569367 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH4)) = q11EdgeS004G012082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 3 2 q11EdgeS004G012082E2LogH4 q11EdgeS004G012082E2LogH3 q11EdgeS004G012082E2LogH4_exact hBridge32
theorem q11EdgeS004G012082E2LogH2_exact : hsum (q11EdgeS004G012082E2LogY ^ 2) 2 4 = q11EdgeS004G012082E2LogH2 := by
  have hBridge1 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt2 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge6 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge8 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E2LogH2 = N3.frac (45916522373940176641270263003413737176227853999649594418068024133152) (229579236945537481640096909703974471256348106748272497941496019774235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E2LogH3 = N3.frac (350415515691022561554344437044497827582454261) (2452869346269998011619701105495018929037569367) := rfl
  have hInt19 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2452869346269998011619701105495018929037569367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45915847389107496328019381940794894251269621349654499588299203954847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (385248256687057401 : Int) * (350415515691022561554344437044497827582454261 : Int) * (45915847389107496328019381940794894251269621349654499588299203954847 : Int) = (134996966536062650176212523768584991646529999018965953764035661 : Int) * 18719238943130132392441 * 2452869346269998011619701105495018929037569367 := rfl
  have hBridge23 : ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH3) = N3.frac (134996966536062650176212523768584991646529999018965953764035661) (45915847389107496328019381940794894251269621349654499588299203954847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45915847389107496328019381940794894251269621349654499588299203954847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229579236945537481640096909703974471256348106748272497941496019774235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45915847389107496328019381940794894251269621349654499588299203954847 + (134996966536062650176212523768584991646529999018965953764035661 : Int) * 5) * (229579236945537481640096909703974471256348106748272497941496019774235 : Int) = (45916522373940176641270263003413737176227853999649594418068024133152 : Int) * 5 * 45915847389107496328019381940794894251269621349654499588299203954847 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH3)) = N3.frac (45916522373940176641270263003413737176227853999649594418068024133152) (229579236945537481640096909703974471256348106748272497941496019774235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229579236945537481640096909703974471256348106748272497941496019774235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229579236945537481640096909703974471256348106748272497941496019774235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45916522373940176641270263003413737176227853999649594418068024133152 : Int) * 229579236945537481640096909703974471256348106748272497941496019774235 = (45916522373940176641270263003413737176227853999649594418068024133152 : Int) * 229579236945537481640096909703974471256348106748272497941496019774235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH3)) = q11EdgeS004G012082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 2 3 q11EdgeS004G012082E2LogH3 q11EdgeS004G012082E2LogH2 q11EdgeS004G012082E2LogH3_exact hBridge32
theorem q11EdgeS004G012082E2LogH1_exact : hsum (q11EdgeS004G012082E2LogY ^ 2) 1 5 = q11EdgeS004G012082E2LogH1 := by
  have hBridge1 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt2 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge6 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge8 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E2LogH1 = N3.frac (4297601660545598369900225329112075523156128450962972159039853610377602738669160367313731491) (12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E2LogH2 = N3.frac (45916522373940176641270263003413737176227853999649594418068024133152) (229579236945537481640096909703974471256348106748272497941496019774235) := rfl
  have hInt19 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229579236945537481640096909703974471256348106748272497941496019774235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4297548592765005291741951592129057447594534562837560207582213186138288004737505245240557635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (385248256687057401 : Int) * (45916522373940176641270263003413737176227853999649594418068024133152 : Int) * (4297548592765005291741951592129057447594534562837560207582213186138288004737505245240557635 : Int) = (17689260197692719424578994339358520531296041803983819213474746438244643885040691057952 : Int) * 18719238943130132392441 * 229579236945537481640096909703974471256348106748272497941496019774235 := rfl
  have hBridge23 : ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH2) = N3.frac (17689260197692719424578994339358520531296041803983819213474746438244643885040691057952) (4297548592765005291741951592129057447594534562837560207582213186138288004737505245240557635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4297548592765005291741951592129057447594534562837560207582213186138288004737505245240557635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4297548592765005291741951592129057447594534562837560207582213186138288004737505245240557635 + (17689260197692719424578994339358520531296041803983819213474746438244643885040691057952 : Int) * 3) * (12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905 : Int) = (4297601660545598369900225329112075523156128450962972159039853610377602738669160367313731491 : Int) * 3 * 4297548592765005291741951592129057447594534562837560207582213186138288004737505245240557635 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH2)) = N3.frac (4297601660545598369900225329112075523156128450962972159039853610377602738669160367313731491) (12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4297601660545598369900225329112075523156128450962972159039853610377602738669160367313731491 : Int) * 12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905 = (4297601660545598369900225329112075523156128450962972159039853610377602738669160367313731491 : Int) * 12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH2)) = q11EdgeS004G012082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 1 4 q11EdgeS004G012082E2LogH2 q11EdgeS004G012082E2LogH1 q11EdgeS004G012082E2LogH2_exact hBridge32
theorem q11EdgeS004G012082E2LogH0_exact : hsum (q11EdgeS004G012082E2LogY ^ 2) 0 6 = q11EdgeS004G012082E2LogH0 := by
  have hBridge1 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt2 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge6 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge8 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082E2LogH0 = N3.frac (80447390858863338916387615594706196775508546432567510327883240518834908776886449228688439933887112934409438275332) (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082E2LogH1 = N3.frac (4297601660545598369900225329112075523156128450962972159039853610377602738669160367313731491) (12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905) := rfl
  have hInt19 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (385248256687057401 : Int) * (4297601660545598369900225329112075523156128450962972159039853610377602738669160367313731491 : Int) * (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 : Int) = (551881182553531602636082586686979522590099449366943825195811278906185144499873386244149994192935801939438297 : Int) * 18719238943130132392441 * 12892645778295015875225854776387172342783603688512680622746639558414864014212515735721672905 := rfl
  have hBridge23 : ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH1) = N3.frac (551881182553531602636082586686979522590099449366943825195811278906185144499873386244149994192935801939438297) (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 + (551881182553531602636082586686979522590099449366943825195811278906185144499873386244149994192935801939438297 : Int) * 1) * (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 : Int) = (80447390858863338916387615594706196775508546432567510327883240518834908776886449228688439933887112934409438275332 : Int) * 1 * 80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH1)) = N3.frac (80447390858863338916387615594706196775508546432567510327883240518834908776886449228688439933887112934409438275332) (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80447390858863338916387615594706196775508546432567510327883240518834908776886449228688439933887112934409438275332 : Int) * 80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 = (80447390858863338916387615594706196775508546432567510327883240518834908776886449228688439933887112934409438275332 : Int) * 80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082E2LogY ^ 2) * q11EdgeS004G012082E2LogH1)) = q11EdgeS004G012082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 0 5 q11EdgeS004G012082E2LogH1 q11EdgeS004G012082E2LogH0 q11EdgeS004G012082E2LogH1_exact hBridge32
theorem q11EdgeS004G012082E2LogP0_exact : (q11EdgeS004G012082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082E2LogP0 := by
  have hBridge1 : q11EdgeS004G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082E2LogP1_exact : (q11EdgeS004G012082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082E2LogP1 := by
  have hBridge1 : q11EdgeS004G012082E2LogP1 = N3.frac (385248256687057401) (18719238943130132392441) := rfl
  have hBridge2 : q11EdgeS004G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt4 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge8 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge10 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (385248256687057401 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 1 * 18719238943130132392441 := rfl
  have hBridge15 : (q11EdgeS004G012082E2LogP0 * (q11EdgeS004G012082E2LogY ^ 2)) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (385248256687057401 : Int) * 18719238943130132392441 = (385248256687057401 : Int) * 18719238943130132392441 := rfl
  have hBridge19 : (q11EdgeS004G012082E2LogP0 * (q11EdgeS004G012082E2LogY ^ 2)) = q11EdgeS004G012082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 0 q11EdgeS004G012082E2LogP0 q11EdgeS004G012082E2LogP1 q11EdgeS004G012082E2LogP0_exact hBridge19
theorem q11EdgeS004G012082E2LogP2_exact : (q11EdgeS004G012082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082E2LogP2 := by
  have hBridge1 : q11EdgeS004G012082E2LogP2 = N3.frac (148416219280416867486333184268874801) (350409906609999715945671586499288418433938481) := rfl
  have hBridge2 : q11EdgeS004G012082E2LogP1 = N3.frac (385248256687057401) (18719238943130132392441) := rfl
  have hBridge3 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt4 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge8 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge10 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge9.trans hBridge8
  have hInt11 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350409906609999715945671586499288418433938481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (385248256687057401 : Int) * (385248256687057401 : Int) * (350409906609999715945671586499288418433938481 : Int) = (148416219280416867486333184268874801 : Int) * 18719238943130132392441 * 18719238943130132392441 := rfl
  have hBridge15 : (q11EdgeS004G012082E2LogP1 * (q11EdgeS004G012082E2LogY ^ 2)) = N3.frac (148416219280416867486333184268874801) (350409906609999715945671586499288418433938481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350409906609999715945671586499288418433938481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350409906609999715945671586499288418433938481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148416219280416867486333184268874801 : Int) * 350409906609999715945671586499288418433938481 = (148416219280416867486333184268874801 : Int) * 350409906609999715945671586499288418433938481 := rfl
  have hBridge19 : (q11EdgeS004G012082E2LogP1 * (q11EdgeS004G012082E2LogY ^ 2)) = q11EdgeS004G012082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 1 q11EdgeS004G012082E2LogP1 q11EdgeS004G012082E2LogP2 q11EdgeS004G012082E2LogP1_exact hBridge19
theorem q11EdgeS004G012082E2LogP3_exact : (q11EdgeS004G012082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082E2LogP3 := by
  have hBridge1 : q11EdgeS004G012082E2LogP3 = N3.frac (57177089741864635037142266246232132771424261969452201) (6559406769872499475431340277256413464467088764236357084042743422121) := rfl
  have hBridge2 : q11EdgeS004G012082E2LogP2 = N3.frac (148416219280416867486333184268874801) (350409906609999715945671586499288418433938481) := rfl
  have hBridge3 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt4 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge8 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge10 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge9.trans hBridge8
  have hInt11 : (350409906609999715945671586499288418433938481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6559406769872499475431340277256413464467088764236357084042743422121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148416219280416867486333184268874801 : Int) * (385248256687057401 : Int) * (6559406769872499475431340277256413464467088764236357084042743422121 : Int) = (57177089741864635037142266246232132771424261969452201 : Int) * 350409906609999715945671586499288418433938481 * 18719238943130132392441 := rfl
  have hBridge15 : (q11EdgeS004G012082E2LogP2 * (q11EdgeS004G012082E2LogY ^ 2)) = N3.frac (57177089741864635037142266246232132771424261969452201) (6559406769872499475431340277256413464467088764236357084042743422121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6559406769872499475431340277256413464467088764236357084042743422121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6559406769872499475431340277256413464467088764236357084042743422121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57177089741864635037142266246232132771424261969452201 : Int) * 6559406769872499475431340277256413464467088764236357084042743422121 = (57177089741864635037142266246232132771424261969452201 : Int) * 6559406769872499475431340277256413464467088764236357084042743422121 := rfl
  have hBridge19 : (q11EdgeS004G012082E2LogP2 * (q11EdgeS004G012082E2LogY ^ 2)) = q11EdgeS004G012082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 2 q11EdgeS004G012082E2LogP2 q11EdgeS004G012082E2LogP3 q11EdgeS004G012082E2LogP2_exact hBridge19
theorem q11EdgeS004G012082E2LogP4_exact : (q11EdgeS004G012082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082E2LogP4 := by
  have hBridge1 : q11EdgeS004G012082E2LogP4 = N3.frac (22027374145492783510924830337681099635737918744440266207686426612789601) (122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361) := rfl
  have hBridge2 : q11EdgeS004G012082E2LogP3 = N3.frac (57177089741864635037142266246232132771424261969452201) (6559406769872499475431340277256413464467088764236357084042743422121) := rfl
  have hBridge3 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt4 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge8 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge10 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge9.trans hBridge8
  have hInt11 : (6559406769872499475431340277256413464467088764236357084042743422121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57177089741864635037142266246232132771424261969452201 : Int) * (385248256687057401 : Int) * (122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361 : Int) = (22027374145492783510924830337681099635737918744440266207686426612789601 : Int) * 6559406769872499475431340277256413464467088764236357084042743422121 * 18719238943130132392441 := rfl
  have hBridge15 : (q11EdgeS004G012082E2LogP3 * (q11EdgeS004G012082E2LogY ^ 2)) = N3.frac (22027374145492783510924830337681099635737918744440266207686426612789601) (122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22027374145492783510924830337681099635737918744440266207686426612789601 : Int) * 122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361 = (22027374145492783510924830337681099635737918744440266207686426612789601 : Int) * 122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361 := rfl
  have hBridge19 : (q11EdgeS004G012082E2LogP3 * (q11EdgeS004G012082E2LogY ^ 2)) = q11EdgeS004G012082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 3 q11EdgeS004G012082E2LogP3 q11EdgeS004G012082E2LogP4 q11EdgeS004G012082E2LogP3_exact hBridge19
theorem q11EdgeS004G012082E2LogP5_exact : (q11EdgeS004G012082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082E2LogP5 := by
  have hBridge1 : q11EdgeS004G012082E2LogP5 = N3.frac (8486007488944655539426215537959203757003397151917463422391242147850343571746312622887001) (2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201) := rfl
  have hBridge2 : q11EdgeS004G012082E2LogP4 = N3.frac (22027374145492783510924830337681099635737918744440266207686426612789601) (122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361) := rfl
  have hBridge3 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt4 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge8 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge10 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge9.trans hBridge8
  have hInt11 : (122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22027374145492783510924830337681099635737918744440266207686426612789601 : Int) * (385248256687057401 : Int) * (2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201 : Int) = (8486007488944655539426215537959203757003397151917463422391242147850343571746312622887001 : Int) * 122787102650428722621198616917973069931272416081073148788063233889665371563928721292587361 * 18719238943130132392441 := rfl
  have hBridge15 : (q11EdgeS004G012082E2LogP4 * (q11EdgeS004G012082E2LogY ^ 2)) = N3.frac (8486007488944655539426215537959203757003397151917463422391242147850343571746312622887001) (2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8486007488944655539426215537959203757003397151917463422391242147850343571746312622887001 : Int) * 2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201 = (8486007488944655539426215537959203757003397151917463422391242147850343571746312622887001 : Int) * 2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201 := rfl
  have hBridge19 : (q11EdgeS004G012082E2LogP4 * (q11EdgeS004G012082E2LogY ^ 2)) = q11EdgeS004G012082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 4 q11EdgeS004G012082E2LogP4 q11EdgeS004G012082E2LogP5 q11EdgeS004G012082E2LogP4_exact hBridge19
theorem q11EdgeS004G012082E2LogP6_exact : (q11EdgeS004G012082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082E2LogP6 := by
  have hBridge1 : q11EdgeS004G012082E2LogP6 = N3.frac (3269219591349242077305540044437313725310273916167759434787231972633731045279792603759081402334492023744401) (43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641) := rfl
  have hBridge2 : q11EdgeS004G012082E2LogP5 = N3.frac (8486007488944655539426215537959203757003397151917463422391242147850343571746312622887001) (2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201) := rfl
  have hBridge3 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hInt4 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge8 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge10 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge9.trans hBridge8
  have hInt11 : (2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8486007488944655539426215537959203757003397151917463422391242147850343571746312622887001 : Int) * (385248256687057401 : Int) * (43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641 : Int) = (3269219591349242077305540044437313725310273916167759434787231972633731045279792603759081402334492023744401 : Int) * 2298481113648022439565285128917700279885313038089089810973086991644457216906912838722919879539797714245928538201 * 18719238943130132392441 := rfl
  have hBridge15 : (q11EdgeS004G012082E2LogP5 * (q11EdgeS004G012082E2LogY ^ 2)) = N3.frac (3269219591349242077305540044437313725310273916167759434787231972633731045279792603759081402334492023744401) (43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3269219591349242077305540044437313725310273916167759434787231972633731045279792603759081402334492023744401 : Int) * 43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641 = (3269219591349242077305540044437313725310273916167759434787231972633731045279792603759081402334492023744401 : Int) * 43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641 := rfl
  have hBridge19 : (q11EdgeS004G012082E2LogP5 * (q11EdgeS004G012082E2LogY ^ 2)) = q11EdgeS004G012082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2LogY ^ 2) 5 q11EdgeS004G012082E2LogP5 q11EdgeS004G012082E2LogP6 q11EdgeS004G012082E2LogP5_exact hBridge19
def q11EdgeS004G012082E2LogPositive : QI := ⟨((-386049722349 : Rat) / 549755813888), ((-96512430587 : Rat) / 137438953472)⟩
theorem q11EdgeS004G012082E2LogPositive_exact : logPos q11EdgeS004G012082E2LogArgument q11EdgeS004G012082E2LogK = q11EdgeS004G012082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082E2LogArgument q11EdgeS004G012082E2LogK q11EdgeS004G012082E2LogDown q11EdgeS004G012082E2LogUp q11EdgeS004G012082E2LogY q11EdgeS004G012082E2LogH0 q11EdgeS004G012082E2LogP6 q11EdgeS004G012082E2LogPositive
    q11EdgeS004G012082E2LogDown_exact q11EdgeS004G012082E2LogUp_exact q11EdgeS004G012082E2LogY_exact q11EdgeS004G012082E2LogH0_exact q11EdgeS004G012082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E2LogDown = N3.frac (68098793035) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G012082E2LogUp = N3.frac (1089580688561) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082E2LogY = N3.frac (-620683701) (136818269771) := rfl
  have hBridge7 : q11EdgeS004G012082E2LogH0 = N3.frac (80447390858863338916387615594706196775508546432567510327883240518834908776886449228688439933887112934409438275332) (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035) := rfl
  have hBridge8 : q11EdgeS004G012082E2LogP6 = N3.frac (3269219591349242077305540044437313725310273916167759434787231972633731045279792603759081402334492023744401) (43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (68098793035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68098793034 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (136818269771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136818269770 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-620683701 : Int) * 1 < (0 : Int) * 136818269771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620683700 rfl
  have hBridge16 : q11EdgeS004G012082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082E2LogY) = N3.frac (620683701) (136818269771) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-620683701) (136818269771))
  have hInt18 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-620683701 : Int) * (80447390858863338916387615594706196775508546432567510327883240518834908776886449228688439933887112934409438275332 : Int) * (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 : Int) = (-49932384294072865851840794797887558222256910756896349242666293221103611387635264564010936274081248572334220398064122763732 : Int) * 136818269771 * 80446838977680785384784979512119509795985956333118143384058044707556002591741949355302195783892919998607498837035 := rfl
  have hBridge22 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0) = N3.frac (-49932384294072865851840794797887558222256910756896349242666293221103611387635264564010936274081248572334220398064122763732) (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-49932384294072865851840794797887558222256910756896349242666293221103611387635264564010936274081248572334220398064122763732 : Int) * (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 : Int) = (-99864768588145731703681589595775116444513821513792698485332586442207222775270529128021872548162497144668440796128245527464 : Int) * 1 * 11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) = N3.frac (-99864768588145731703681589595775116444513821513792698485332586442207222775270529128021872548162497144668440796128245527464) (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5886717861045239621470924138528400799748575383490351559005703335818887439532504053046965004278551093117070515834364464820130462986263857571321211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (620683701 : Int) * (3269219591349242077305540044437313725310273916167759434787231972633731045279792603759081402334492023744401 : Int) * (5886717861045239621470924138528400799748575383490351559005703335818887439532504053046965004278551093117070515834364464820130462986263857571321211 : Int) = (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101 : Int) * 136818269771 * 43025817172649177291947820553384074411067530846756183387736662154919683409307189411021725237444722641880444774115228310462613992138641 := rfl
  have hBridge32 : ((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) = N3.frac (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101) (5886717861045239621470924138528400799748575383490351559005703335818887439532504053046965004278551093117070515834364464820130462986263857571321211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (136818269771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-620683701 : Int) * (-620683701 : Int) * (18719238943130132392441 : Int) = (385248256687057401 : Int) * 136818269771 * 136818269771 := rfl
  have hBridge37 : (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) = N3.frac (385248256687057401) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082E2LogY ^ 2) = (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogY) := pow_two q11EdgeS004G012082E2LogY
  have hBridge39 : (q11EdgeS004G012082E2LogY ^ 2) = N3.frac (385248256687057401) (18719238943130132392441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18719238943130132392441 - (385248256687057401 : Int) * 1) * (18719238943130132392441 : Int) = (18718853694873445335040 : Int) * 1 * 18719238943130132392441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2)) = N3.frac (18718853694873445335040) (18719238943130132392441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5886717861045239621470924138528400799748575383490351559005703335818887439532504053046965004278551093117070515834364464820130462986263857571321211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18719238943130132392441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5886596710404422114793480342156170574745563856133908318999000259431088454579456119754256538314002449295803060340303066836301729238000846336163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18718853694873445335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101 : Int) * 18719238943130132392441 * (5886596710404422114793480342156170574745563856133908318999000259431088454579456119754256538314002449295803060340303066836301729238000846336163840 : Int) = (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101 : Int) * 5886717861045239621470924138528400799748575383490351559005703335818887439532504053046965004278551093117070515834364464820130462986263857571321211 * (18718853694873445335040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))) = N3.frac (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101) (5886596710404422114793480342156170574745563856133908318999000259431088454579456119754256538314002449295803060340303066836301729238000846336163840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5886596710404422114793480342156170574745563856133908318999000259431088454579456119754256538314002449295803060340303066836301729238000846336163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101 : Int) * (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) = (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101 : Int) * 1 * 5886596710404422114793480342156170574745563856133908318999000259431088454579456119754256538314002449295803060340303066836301729238000846336163840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2)))) = N3.frac (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101) (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G012082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G012082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G012082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G012082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1089580688561 : Int) * 68719476736 - (68098793035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G012082E2LogUp - q11EdgeS004G012082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1089580688560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68098793035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1089580688560 : Int) = (1 : Int) * 1099511627776 * (68098793035 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082E2LogUp - q11EdgeS004G012082E2LogDown) / q11EdgeS004G012082E2LogDown) = N3.frac (1) (1089580688560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-99864768588145731703681589595775116444513821513792698485332586442207222775270529128021872548162497144668440796128245527464 : Int) * 2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 - (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101 : Int) * 11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985) * (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) = (-26705057035341333010999400762099653047863630422213909479648220831979564059770727595882277485488861989894564057480948575881201329274928619301509 : Int) * 11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 * 2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) = N3.frac (-26705057035341333010999400762099653047863630422213909479648220831979564059770727595882277485488861989894564057480948575881201329274928619301509) (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26705057035341333010999400762099653047863630422213909479648220831979564059770727595882277485488861989894564057480948575881201329274928619301509 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920) * (280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 : Int) = (-197109605168388210813861897662100855109087539052365480551613446485110566284258491891917741944400850090553840577037864165579738285281228964190919732066170360181 : Int) * 2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) + ((q11EdgeS004G012082E2LogK : Rat) * L2.hi)) = N3.frac (-197109605168388210813861897662100855109087539052365480551613446485110566284258491891917741944400850090553840577037864165579738285281228964190919732066170360181) (280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-99864768588145731703681589595775116444513821513792698485332586442207222775270529128021872548162497144668440796128245527464 : Int) * 2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 + (2029151315340355156086930702585056345523678187610768662861407288319834902622860253813613157161242549252654690708101 : Int) * 11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985) * (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) = (-26705057035341333010999400758041350417182920110040048074478108140932207684549190270159462908849192184648843549853722261558716230769619237885307 : Int) * 11006597317472527542698665365717875055259483746511984083134712421521175964687325203711155351989320344946401720229023395768985 * 2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) = N3.frac (-26705057035341333010999400758041350417182920110040048074478108140932207684549190270159462908849192184648843549853722261558716230769619237885307) (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1089580688560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (588659671040442211479348034215617057474556385613390831899900025943108845457945611975425653831400244929580306034030306683630172923800084633616384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26705057035341333010999400758041350417182920110040048074478108140932207684549190270159462908849192184648843549853722261558716230769619237885307 : Int) * 1089580688560 + (1 : Int) * 2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920) * (588659671040442211479348034215617057474556385613390831899900025943108845457945611975425653831400244929580306034030306683630172923800084633616384 : Int) = (-5341011406528004024842327749615698525395370845722824752208621334367742851049284713005683294733770436162117287995747489325894136269962072192895 : Int) * 2943298355202211057396740171078085287372781928066954159499500129715544227289728059877128269157001224647901530170151533418150864619000423168081920 * 1089580688560 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) + ((q11EdgeS004G012082E2LogUp - q11EdgeS004G012082E2LogDown) / q11EdgeS004G012082E2LogDown)) = N3.frac (-5341011406528004024842327749615698525395370845722824752208621334367742851049284713005683294733770436162117287995747489325894136269962072192895) (588659671040442211479348034215617057474556385613390831899900025943108845457945611975425653831400244929580306034030306683630172923800084633616384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (588659671040442211479348034215617057474556385613390831899900025943108845457945611975425653831400244929580306034030306683630172923800084633616384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5341011406528004024842327749615698525395370845722824752208621334367742851049284713005683294733770436162117287995747489325894136269962072192895 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 588659671040442211479348034215617057474556385613390831899900025943108845457945611975425653831400244929580306034030306683630172923800084633616384) * (280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 : Int) = (-197109605168130593541510531583798150157011245453744315180102187779188648944549800851824376729184238431602929447404989452263809618394396746807040560254208192139 : Int) * 588659671040442211479348034215617057474556385613390831899900025943108845457945611975425653831400244929580306034030306683630172923800084633616384 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) + ((q11EdgeS004G012082E2LogUp - q11EdgeS004G012082E2LogDown) / q11EdgeS004G012082E2LogDown)) + ((q11EdgeS004G012082E2LogK : Rat) * L2.lo)) = N3.frac (-197109605168130593541510531583798150157011245453744315180102187779188648944549800851824376729184238431602929447404989452263809618394396746807040560254208192139) (280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-772099444698 : Int) * 280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 ≤ (-197109605168388210813861897662100855109087539052365480551613446485110566284258491891917741944400850090553840577037864165579738285281228964190919732066170360181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15940272717256096984790695036129451864853785438266094612547923812565886501819971991099937407671090316012098862960279901730710156068809373367243534864476012544 rfl
  have hInt115 : (-197109605168388210813861897662100855109087539052365480551613446485110566284258491891917741944400850090553840577037864165579738285281228964190919732066170360181 : Int) * 1099511627776 < ((-772099444698 : Int)+1) * 280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264754531970454765880346421498874714487683553587894542241576157771939597820702006375477999638093949571216059150397982486322312669076952418632756465135523987455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) + ((q11EdgeS004G012082E2LogK : Rat) * L2.hi))) = N3.frac (-772099444698) 1099511627776 := root129_rdn_cert (-772099444698 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-772099444696 : Int)-1) * 280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 < (-197109605168130593541510531583798150157011245453744315180102187779188648944549800851824376729184238431602929447404989452263809618394396746807040560254208192139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18498654495808869891530175622386931073162773208533294617282467166082849326620460424995249930282107049740966169868088591520249046871520041640542307253942747135 rfl
  have hInt119 : (-197109605168130593541510531583798150157011245453744315180102187779188648944549800851824376729184238431602929447404989452263809618394396746807040560254208192139 : Int) * 1099511627776 ≤ (-772099444696 : Int) * 280694804687710862865137116535004166352537339026160636854124081584505484322521978366577937045765039887228158013358262388053022825145761792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262196150191901992973606940912617235279374565817627342236841614418422634995901517941582687115482932837487191843490173796532773778274241750359457692746057252864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) + ((q11EdgeS004G012082E2LogUp - q11EdgeS004G012082E2LogDown) / q11EdgeS004G012082E2LogDown)) + ((q11EdgeS004G012082E2LogK : Rat) * L2.lo))) = N3.frac (-772099444696) 1099511627776 := root129_rup_cert (-772099444696 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082E2LogPositive.lo = N3.frac (-386049722349) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G012082E2LogPositive.hi = N3.frac (-96512430587) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-772099444698 : Int) * 549755813888 = (-386049722349 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) + ((q11EdgeS004G012082E2LogK : Rat) * L2.hi))) = q11EdgeS004G012082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-772099444696 : Int) * 137438953472 = (-96512430587 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082E2LogY * q11EdgeS004G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082E2LogY) * q11EdgeS004G012082E2LogP6) / ((1 : Rat) - (q11EdgeS004G012082E2LogY ^ 2))))) + ((q11EdgeS004G012082E2LogUp - q11EdgeS004G012082E2LogDown) / q11EdgeS004G012082E2LogDown)) + ((q11EdgeS004G012082E2LogK : Rat) * L2.lo))) = q11EdgeS004G012082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082E2LogValue : QI := ⟨((-386049722349 : Rat) / 549755813888), ((-96512430587 : Rat) / 137438953472)⟩
theorem q11EdgeS004G012082E2LogValue_exact : logI q11EdgeS004G012082E2LogArgument = q11EdgeS004G012082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082E2LogArgument q11EdgeS004G012082E2LogK q11EdgeS004G012082E2LogPositive q11EdgeS004G012082E2LogValue q11EdgeS004G012082E2LogK_exact q11EdgeS004G012082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E2LogArgument = N3.frac (15300579655463212673750376962540614236612641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (15300579655463212673750376962540614236612641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15300579655463212673750376962540614236612640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082E2LogPositive.lo = N3.frac (-386049722349) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G012082E2LogPositive.hi = N3.frac (-96512430587) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G012082E2LogValue.lo = N3.frac (-386049722349) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G012082E2LogValue.hi = N3.frac (-96512430587) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-386049722349 : Int) * 549755813888 = (-386049722349 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G012082E2LogPositive.lo = q11EdgeS004G012082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-96512430587 : Int) * 137438953472 = (-96512430587 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G012082E2LogPositive.hi = q11EdgeS004G012082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082E2AtanMagnitude : Rat := ((834372777562375519121 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082E2AtanReduced : Rat := ((834372777562375519121 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082E2AtanRatio : Rat := ((-484079473100497923516 : Rat) / 16120655110962375519121)
def q11EdgeS004G012082E2AtanDown : Rat := ((-8254177727 : Rat) / 274877906944)
def q11EdgeS004G012082E2AtanUp : Rat := ((-33016710907 : Rat) / 1099511627776)
def q11EdgeS004G012082E2AtanIndex : Nat := 1
theorem q11EdgeS004G012082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082E2AtanArgument = q11EdgeS004G012082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082E2AtanArgument = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (834372777562375519121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 834372777562375519121 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082E2AtanMagnitude = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (834372777562375519121 : Int) * 3821570583350000000000 = (834372777562375519121 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082E2AtanArgument = q11EdgeS004G012082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082E2AtanMagnitude = q11EdgeS004G012082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G012082E2AtanMagnitude = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (834372777562375519121 : Int) * 1 ≤ (1 : Int) * 3821570583350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2987197805787624480879 rfl
  have hBridge6 : q11EdgeS004G012082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082E2AtanReduced = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (834372777562375519121 : Int) * 3821570583350000000000 = (834372777562375519121 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082E2AtanMagnitude = q11EdgeS004G012082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082E2AtanIndex_exact : atIdx q11EdgeS004G012082E2AtanReduced = q11EdgeS004G012082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G012082E2AtanReduced = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt12 : (1 : Int) * 3821570583350000000000 ≤ (834372777562375519121 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2853411637149004152968 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (834372777562375519121 : Int) * 8 < (3 : Int) * 3821570583350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4789729529550995847031 rfl
  have hBridge25 : q11EdgeS004G012082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G012082E2AtanIndex]
theorem q11EdgeS004G012082E2AtanRatio_exact : (q11EdgeS004G012082E2AtanReduced - (q11EdgeS004G012082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082E2AtanReduced * ((q11EdgeS004G012082E2AtanIndex : Rat) / 4)) = q11EdgeS004G012082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G012082E2AtanReduced = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G012082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G012082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((834372777562375519121 : Int) * 4 - (1 : Int) * 3821570583350000000000) * (3821570583350000000000 : Int) = (-121019868275124480879 : Int) * 3821570583350000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G012082E2AtanReduced - ((q11EdgeS004G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-121019868275124480879) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15286282333400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (834372777562375519121 : Int) * (1 : Int) * (15286282333400000000000 : Int) = (834372777562375519121 : Int) * 3821570583350000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G012082E2AtanReduced * ((q11EdgeS004G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (834372777562375519121) (15286282333400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15286282333400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15286282333400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15286282333400000000000 + (834372777562375519121 : Int) * 1) * (15286282333400000000000 : Int) = (16120655110962375519121 : Int) * 1 * 15286282333400000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082E2AtanReduced * ((q11EdgeS004G012082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16120655110962375519121) (15286282333400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15286282333400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16120655110962375519121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16120655110962375519121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-121019868275124480879 : Int) * 15286282333400000000000 * (16120655110962375519121 : Int) = (-484079473100497923516 : Int) * 3821570583350000000000 * (16120655110962375519121 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082E2AtanReduced - ((q11EdgeS004G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082E2AtanReduced * ((q11EdgeS004G012082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-484079473100497923516) (16120655110962375519121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082E2AtanRatio = N3.frac (-484079473100497923516) (16120655110962375519121) := rfl
  have hInt35 : (16120655110962375519121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16120655110962375519121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-484079473100497923516 : Int) * 16120655110962375519121 = (-484079473100497923516 : Int) * 16120655110962375519121 := rfl
  have hBridge38 : ((q11EdgeS004G012082E2AtanReduced - ((q11EdgeS004G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082E2AtanReduced * ((q11EdgeS004G012082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082E2AtanDown_exact : rdn q11EdgeS004G012082E2AtanRatio = q11EdgeS004G012082E2AtanDown := by
  have hBridge1 : q11EdgeS004G012082E2AtanRatio = N3.frac (-484079473100497923516) (16120655110962375519121) := rfl
  have hInt2 : 0 < (16120655110962375519121 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-33016710908 : Int) * 16120655110962375519121 ≤ (-484079473100497923516 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4540536658569374091452 rfl
  have hInt4 : (-484079473100497923516 : Int) * 1099511627776 < ((-33016710908 : Int)+1) * 16120655110962375519121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11580118452393001427668 rfl
  have hBridge5 : (rdn q11EdgeS004G012082E2AtanRatio) = N3.frac (-33016710908) 1099511627776 := root129_rdn_cert (-33016710908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-33016710908 : Int) * 274877906944 = (-8254177727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082E2AtanRatio) = q11EdgeS004G012082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082E2AtanUp_exact : rup q11EdgeS004G012082E2AtanRatio = q11EdgeS004G012082E2AtanUp := by
  have hBridge1 : q11EdgeS004G012082E2AtanRatio = N3.frac (-484079473100497923516) (16120655110962375519121) := rfl
  have hInt2 : 0 < (16120655110962375519121 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-33016710907 : Int)-1) * 16120655110962375519121 < (-484079473100497923516 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4540536658569374091451 rfl
  have hInt4 : (-484079473100497923516 : Int) * 1099511627776 ≤ (-33016710907 : Int) * 16120655110962375519121 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11580118452393001427669 rfl
  have hBridge5 : (rup q11EdgeS004G012082E2AtanRatio) = N3.frac (-33016710907) 1099511627776 := root129_rup_cert (-33016710907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082E2AtanUp = N3.frac (-33016710907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-33016710907 : Int) * 1099511627776 = (-33016710907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082E2AtanRatio) = q11EdgeS004G012082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082E2AtanH0 : Rat := ((8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G012082E2AtanH1 : Rat := ((37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G012082E2AtanH2 : Rat := ((298739487477036481026521023493314653261061739248244591417170420842371653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G012082E2AtanH3 : Rat := ((564793993006488869644777859906696120743424878399 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G012082E2AtanH4 : Rat := ((830523317935517431631735 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G012082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082E2AtanP1 : Rat := ((68131449948902886529 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G012082E2AtanP2 : Rat := ((4641894472139859139423389105068249667841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G012082E2AtanP3 : Rat := ((316259000896685797401329633013428876218968204972970363413889 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G012082E2AtanP4 : Rat := ((21547184290482581516315774887522921624306858353757049854370154561770406829601281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G012082E2AtanP5 : Rat := ((1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G012082E2AtanP6 : Rat := ((100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G012082E2AtanH6_exact : hsum (-q11EdgeS004G012082E2AtanDown ^ 2) 6 0 = q11EdgeS004G012082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge8 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (-68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082E2AtanH5_exact : hsum (-q11EdgeS004G012082E2AtanDown ^ 2) 5 1 = q11EdgeS004G012082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge8 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (-68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-68131449948902886529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH6)) = q11EdgeS004G012082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E2AtanDown ^ 2) 5 0 q11EdgeS004G012082E2AtanH6 q11EdgeS004G012082E2AtanH5 q11EdgeS004G012082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_514ce49ca20fffe3 : q11EdgeS004G012082E2AtanH4 = N3.frac (830523317935517431631735) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanH4_exact : hsum (-q11EdgeS004G012082E2AtanDown ^ 2) 4 2 = q11EdgeS004G012082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge8 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (-68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E2AtanH4 = N3.frac (830523317935517431631735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_514ce49ca20fffe3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-68131449948902886529 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-68131449948902886529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH5) = N3.frac (-68131449948902886529) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-68131449948902886529 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830523317935517431631735 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH5)) = N3.frac (830523317935517431631735) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830523317935517431631735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830523317935517431631735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH5)) = q11EdgeS004G012082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E2AtanDown ^ 2) 4 1 q11EdgeS004G012082E2AtanH5 q11EdgeS004G012082E2AtanH4 q11EdgeS004G012082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4cb5c2fa33602a97 : q11EdgeS004G012082E2AtanH3 = N3.frac (564793993006488869644777859906696120743424878399) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanH3_exact : hsum (-q11EdgeS004G012082E2AtanDown ^ 2) 3 3 = q11EdgeS004G012082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge8 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (-68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E2AtanH3 = N3.frac (564793993006488869644777859906696120743424878399) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4cb5c2fa33602a97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E2AtanH4 = N3.frac (830523317935517431631735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_514ce49ca20fffe3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-68131449948902886529 : Int) * (830523317935517431631735 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-56584757867320464900483427900564752020397815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH4) = N3.frac (-56584757867320464900483427900564752020397815) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-56584757867320464900483427900564752020397815 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564793993006488869644777859906696120743424878399 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH4)) = N3.frac (564793993006488869644777859906696120743424878399) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564793993006488869644777859906696120743424878399 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564793993006488869644777859906696120743424878399 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH4)) = q11EdgeS004G012082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E2AtanDown ^ 2) 3 2 q11EdgeS004G012082E2AtanH4 q11EdgeS004G012082E2AtanH3 q11EdgeS004G012082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d371faab609576ee : q11EdgeS004G012082E2AtanH2 = N3.frac (298739487477036481026521023493314653261061739248244591417170420842371653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanH2_exact : hsum (-q11EdgeS004G012082E2AtanDown ^ 2) 2 4 = q11EdgeS004G012082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge8 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (-68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E2AtanH2 = N3.frac (298739487477036481026521023493314653261061739248244591417170420842371653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d371faab609576ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E2AtanH3 = N3.frac (564793993006488869644777859906696120743424878399) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4cb5c2fa33602a97
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-68131449948902886529 : Int) * (564793993006488869644777859906696120743424878399 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-38480233665962603349367958311802329645383621777055250661281920187071 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH3) = N3.frac (-38480233665962603349367958311802329645383621777055250661281920187071) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-38480233665962603349367958311802329645383621777055250661281920187071 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298739487477036481026521023493314653261061739248244591417170420842371653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH3)) = N3.frac (298739487477036481026521023493314653261061739248244591417170420842371653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298739487477036481026521023493314653261061739248244591417170420842371653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298739487477036481026521023493314653261061739248244591417170420842371653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH3)) = q11EdgeS004G012082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E2AtanDown ^ 2) 2 3 q11EdgeS004G012082E2AtanH3 q11EdgeS004G012082E2AtanH2 q11EdgeS004G012082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c4fbaa1071d7e8ef : q11EdgeS004G012082E2AtanH1 = N3.frac (37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanH1_exact : hsum (-q11EdgeS004G012082E2AtanDown ^ 2) 1 5 = q11EdgeS004G012082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge8 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (-68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E2AtanH1 = N3.frac (37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c4fbaa1071d7e8ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E2AtanH2 = N3.frac (298739487477036481026521023493314653261061739248244591417170420842371653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d371faab609576ee
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68131449948902886529 : Int) * (298739487477036481026521023493314653261061739248244591417170420842371653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-20353554438802611665351849208264909335118409186917322091605207543895812466259362241905162437 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH2) = N3.frac (-20353554438802611665351849208264909335118409186917322091605207543895812466259362241905162437) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-20353554438802611665351849208264909335118409186917322091605207543895812466259362241905162437 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH2)) = N3.frac (37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH2)) = q11EdgeS004G012082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E2AtanDown ^ 2) 1 4 q11EdgeS004G012082E2AtanH2 q11EdgeS004G012082E2AtanH1 q11EdgeS004G012082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_869b4e9dbd83d21b : q11EdgeS004G012082E2AtanH0 = N3.frac (8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanH0_exact : hsum (-q11EdgeS004G012082E2AtanDown ^ 2) 0 6 = q11EdgeS004G012082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge8 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (-68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082E2AtanH0 = N3.frac (8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_869b4e9dbd83d21b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082E2AtanH1 = N3.frac (37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c4fbaa1071d7e8ef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68131449948902886529 : Int) * (37624071288222500262575524472597043506896017505759584589664270296525070607160202968027278346043 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-2563382529847485425659352975016372971154282109761794272001681858670284828682248660695650357136830525678939625154747 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH1) = N3.frac (-2563382529847485425659352975016372971154282109761794272001681858670284828682248660695650357136830525678939625154747) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-2563382529847485425659352975016372971154282109761794272001681858670284828682248660695650357136830525678939625154747 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH1)) = N3.frac (8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082E2AtanDown ^ 2)) * q11EdgeS004G012082E2AtanH1)) = q11EdgeS004G012082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082E2AtanDown ^ 2) 0 5 q11EdgeS004G012082E2AtanH1 q11EdgeS004G012082E2AtanH0 q11EdgeS004G012082E2AtanH1_exact hBridge33
theorem q11EdgeS004G012082E2AtanP0_exact : (q11EdgeS004G012082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3c381bc78b41502 : q11EdgeS004G012082E2AtanP1 = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanP1_exact : (q11EdgeS004G012082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G012082E2AtanP1 = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3c381bc78b41502
  have hBridge2 : q11EdgeS004G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge10 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (68131449948902886529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E2AtanP0 * (q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68131449948902886529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (68131449948902886529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E2AtanP0 * (q11EdgeS004G012082E2AtanDown ^ 2)) = q11EdgeS004G012082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2AtanDown ^ 2) 0 q11EdgeS004G012082E2AtanP0 q11EdgeS004G012082E2AtanP1 q11EdgeS004G012082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e2c4d052678afa24 : q11EdgeS004G012082E2AtanP2 = N3.frac (4641894472139859139423389105068249667841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanP2_exact : (q11EdgeS004G012082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G012082E2AtanP2 = N3.frac (4641894472139859139423389105068249667841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e2c4d052678afa24
  have hBridge2 : q11EdgeS004G012082E2AtanP1 = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3c381bc78b41502
  have hBridge3 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge10 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68131449948902886529 : Int) * (68131449948902886529 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (4641894472139859139423389105068249667841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E2AtanP1 * (q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (4641894472139859139423389105068249667841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4641894472139859139423389105068249667841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (4641894472139859139423389105068249667841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E2AtanP1 * (q11EdgeS004G012082E2AtanDown ^ 2)) = q11EdgeS004G012082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2AtanDown ^ 2) 1 q11EdgeS004G012082E2AtanP1 q11EdgeS004G012082E2AtanP2 q11EdgeS004G012082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a23bd0a6a131337 : q11EdgeS004G012082E2AtanP3 = N3.frac (316259000896685797401329633013428876218968204972970363413889) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanP3_exact : (q11EdgeS004G012082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G012082E2AtanP3 = N3.frac (316259000896685797401329633013428876218968204972970363413889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5a23bd0a6a131337
  have hBridge2 : q11EdgeS004G012082E2AtanP2 = N3.frac (4641894472139859139423389105068249667841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e2c4d052678afa24
  have hBridge3 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge10 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4641894472139859139423389105068249667841 : Int) * (68131449948902886529 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (316259000896685797401329633013428876218968204972970363413889 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E2AtanP2 * (q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (316259000896685797401329633013428876218968204972970363413889) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316259000896685797401329633013428876218968204972970363413889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (316259000896685797401329633013428876218968204972970363413889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E2AtanP2 * (q11EdgeS004G012082E2AtanDown ^ 2)) = q11EdgeS004G012082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2AtanDown ^ 2) 2 q11EdgeS004G012082E2AtanP2 q11EdgeS004G012082E2AtanP3 q11EdgeS004G012082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b6791477b0547d7 : q11EdgeS004G012082E2AtanP4 = N3.frac (21547184290482581516315774887522921624306858353757049854370154561770406829601281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanP4_exact : (q11EdgeS004G012082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G012082E2AtanP4 = N3.frac (21547184290482581516315774887522921624306858353757049854370154561770406829601281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b6791477b0547d7
  have hBridge2 : q11EdgeS004G012082E2AtanP3 = N3.frac (316259000896685797401329633013428876218968204972970363413889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5a23bd0a6a131337
  have hBridge3 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge10 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (316259000896685797401329633013428876218968204972970363413889 : Int) * (68131449948902886529 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (21547184290482581516315774887522921624306858353757049854370154561770406829601281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E2AtanP3 * (q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (21547184290482581516315774887522921624306858353757049854370154561770406829601281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21547184290482581516315774887522921624306858353757049854370154561770406829601281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (21547184290482581516315774887522921624306858353757049854370154561770406829601281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E2AtanP3 * (q11EdgeS004G012082E2AtanDown ^ 2)) = q11EdgeS004G012082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2AtanDown ^ 2) 3 q11EdgeS004G012082E2AtanP3 q11EdgeS004G012082E2AtanP4 q11EdgeS004G012082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37422ae05bc6cb43 : q11EdgeS004G012082E2AtanP5 = N3.frac (1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanP5_exact : (q11EdgeS004G012082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G012082E2AtanP5 = N3.frac (1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_37422ae05bc6cb43
  have hBridge2 : q11EdgeS004G012082E2AtanP4 = N3.frac (21547184290482581516315774887522921624306858353757049854370154561770406829601281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b6791477b0547d7
  have hBridge3 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge10 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21547184290482581516315774887522921624306858353757049854370154561770406829601281 : Int) * (68131449948902886529 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E2AtanP4 * (q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E2AtanP4 * (q11EdgeS004G012082E2AtanDown ^ 2)) = q11EdgeS004G012082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2AtanDown ^ 2) 4 q11EdgeS004G012082E2AtanP4 q11EdgeS004G012082E2AtanP5 q11EdgeS004G012082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0d2d82ca6e618b8 : q11EdgeS004G012082E2AtanP6 = N3.frac (100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanP6_exact : (q11EdgeS004G012082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G012082E2AtanP6 = N3.frac (100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e0d2d82ca6e618b8
  have hBridge2 : q11EdgeS004G012082E2AtanP5 = N3.frac (1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_37422ae05bc6cb43
  have hBridge3 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8254177727 : Int) * (-8254177727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (68131449948902886529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082E2AtanDown ^ 2) = (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanDown) := pow_two q11EdgeS004G012082E2AtanDown
  have hBridge10 : (q11EdgeS004G012082E2AtanDown ^ 2) = N3.frac (68131449948902886529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1468040908026800557778455307872329171205330516235433581275079231442576571512047439965479983056043649 : Int) * (68131449948902886529 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082E2AtanP5 * (q11EdgeS004G012082E2AtanDown ^ 2)) = N3.frac (100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082E2AtanP5 * (q11EdgeS004G012082E2AtanDown ^ 2)) = q11EdgeS004G012082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082E2AtanDown ^ 2) 5 q11EdgeS004G012082E2AtanP5 q11EdgeS004G012082E2AtanP6 q11EdgeS004G012082E2AtanP5_exact hBridge19
def q11EdgeS004G012082E2AtanSeries : QI := ⟨((-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903 : Rat) / (45045 * 2 ^ 494)), ((-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G012082E2AtanShifted : QI := ⟨((47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G012082E2AtanPositive : QI := ⟨((47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G012082E2AtanValue : QI := ⟨((29543762031 : Rat) / 137438953472), ((118175048125 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ae7d959527a9f281 : q11EdgeS004G012082E2AtanSeries.lo = N3.frac (-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d00f40ecdaa3755 : q11EdgeS004G012082E2AtanSeries.hi = N3.frac (-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanSeries_exact : atser q11EdgeS004G012082E2AtanRatio = q11EdgeS004G012082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082E2AtanRatio q11EdgeS004G012082E2AtanDown q11EdgeS004G012082E2AtanUp q11EdgeS004G012082E2AtanH0 q11EdgeS004G012082E2AtanP6 q11EdgeS004G012082E2AtanSeries
    q11EdgeS004G012082E2AtanDown_exact q11EdgeS004G012082E2AtanUp_exact q11EdgeS004G012082E2AtanH0_exact q11EdgeS004G012082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E2AtanDown = N3.frac (-8254177727) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G012082E2AtanUp = N3.frac (-33016710907) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082E2AtanH0 = N3.frac (8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_869b4e9dbd83d21b
  have hBridge7 : q11EdgeS004G012082E2AtanP6 = N3.frac (100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e0d2d82ca6e618b8
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-8254177727 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8254177726 rfl
  have hBridge11 : q11EdgeS004G012082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-8254177727 : Int) * (8530433584376831918983520268712334991691426753650411499755550608498293836311182424373706385466377712936506434525665093 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-70411714893816021200496441482058410458582104766833142545666931777287913901181145808299309171354251425489711177053928620501983611 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanH0) = N3.frac (-70411714893816021200496441482058410458582104766833142545666931777287913901181145808299309171354251425489711177053928620501983611) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G012082E2AtanDown) = N3.frac (8254177727) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8254177727) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8254177727 : Int) * (100019755648169908004739636075646378766062772558226472042823039449771709199607678458478867108132494052467230314718104321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (825580839331106502964360914529686026739041080733979756157658122428747977310122696670153959184140132972834981861125376970060658367 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G012082E2AtanDown) * q11EdgeS004G012082E2AtanP6) = N3.frac (825580839331106502964360914529686026739041080733979756157658122428747977310122696670153959184140132972834981861125376970060658367) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (825580839331106502964360914529686026739041080733979756157658122428747977310122696670153959184140132972834981861125376970060658367 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (825580839331106502964360914529686026739041080733979756157658122428747977310122696670153959184140132972834981861125376970060658367 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G012082E2AtanDown) * q11EdgeS004G012082E2AtanP6) / (13 : Rat)) = N3.frac (825580839331106502964360914529686026739041080733979756157658122428747977310122696670153959184140132972834981861125376970060658367) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-70411714893816021200496441482058410458582104766833142545666931777287913901181145808299309171354251425489711177053928620501983611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (825580839331106502964360914529686026739041080733979756157658122428747977310122696670153959184140132972834981861125376970060658367 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanH0) - (((-q11EdgeS004G012082E2AtanDown) * q11EdgeS004G012082E2AtanP6) / (13 : Rat))) = N3.frac (-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-70411714893816021200496441482058410458582104766833142545666931777287913901181145808299309171354251425489711177053928620501983611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (825580839331106502964360914529686026739041080733979756157658122428747977310122696670153959184140132972834981861125376970060658367 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-69162063862513477112110295789677653103018283661850136405661168879591311558261214666775050037207629417791570148918771763803796151977641510244176643899593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanH0) + (((-q11EdgeS004G012082E2AtanDown) * q11EdgeS004G012082E2AtanP6) / (13 : Rat))) = N3.frac (-69162063862513477112110295789677653103018283661850136405661168879591311558261214666775050037207629417791570148918771763803796151977641510244176643899593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-33016710907 : Int) * 274877906944 - (-8254177727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G012082E2AtanUp - q11EdgeS004G012082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-69162063862513477112110295789677653103018283661850136405661168879591311558261214666775050037207629417791570148918771763803796151977641510244176643899593 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanH0) + (((-q11EdgeS004G012082E2AtanDown) * q11EdgeS004G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G012082E2AtanUp - q11EdgeS004G012082E2AtanDown)) = N3.frac (-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G012082E2AtanSeries.lo = N3.frac (-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae7d959527a9f281
  have hBridge53 : q11EdgeS004G012082E2AtanSeries.hi = N3.frac (-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d00f40ecdaa3755
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanH0) - (((-q11EdgeS004G012082E2AtanDown) * q11EdgeS004G012082E2AtanP6) / (13 : Rat))) = q11EdgeS004G012082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G012082E2AtanDown * q11EdgeS004G012082E2AtanH0) + (((-q11EdgeS004G012082E2AtanDown) * q11EdgeS004G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G012082E2AtanUp - q11EdgeS004G012082E2AtanDown)) = q11EdgeS004G012082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b8187e471cfd42b8 : q11EdgeS004G012082E2AtanShifted.lo = N3.frac (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f03ac28ed2a25504 : q11EdgeS004G012082E2AtanShifted.hi = N3.frac (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanShifted_exact : atanS q11EdgeS004G012082E2AtanReduced = q11EdgeS004G012082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082E2AtanReduced q11EdgeS004G012082E2AtanRatio q11EdgeS004G012082E2AtanIndex q11EdgeS004G012082E2AtanSeries q11EdgeS004G012082E2AtanShifted
    q11EdgeS004G012082E2AtanIndex_exact q11EdgeS004G012082E2AtanRatio_exact q11EdgeS004G012082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082E2AtanSeries.lo = N3.frac (-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae7d959527a9f281
  have hBridge9 : q11EdgeS004G012082E2AtanSeries.hi = N3.frac (-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d00f40ecdaa3755
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-69162063862513477117831571006242221168561304799540860570962723569077791268433785455206273519966779705715737086064862885305542576275240372646697006382903 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G012082E2AtanSeries.lo) = N3.frac (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-69162063860418088290612976597050818483734113149852710799762913389967009092847333275858697432009019761509875441034960705515523512936613277901076024410313 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G012082E2AtanSeries.hi) = N3.frac (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082E2AtanShifted.lo = N3.frac (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b8187e471cfd42b8
  have hBridge21 : q11EdgeS004G012082E2AtanShifted.hi = N3.frac (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f03ac28ed2a25504
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G012082E2AtanSeries.lo) = q11EdgeS004G012082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G012082E2AtanSeries.hi) = q11EdgeS004G012082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_801b18bf9cee051a : q11EdgeS004G012082E2AtanPositive.lo = N3.frac (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d6b9d6950332159 : q11EdgeS004G012082E2AtanPositive.hi = N3.frac (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082E2AtanPositive_exact : atanP q11EdgeS004G012082E2AtanMagnitude = q11EdgeS004G012082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082E2AtanMagnitude q11EdgeS004G012082E2AtanReduced q11EdgeS004G012082E2AtanShifted q11EdgeS004G012082E2AtanPositive
    q11EdgeS004G012082E2AtanReduced_exact q11EdgeS004G012082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E2AtanMagnitude = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hInt5 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (834372777562375519121 : Int) * 1 ≤ (1 : Int) * 3821570583350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2987197805787624480879 rfl
  have hBridge8 : q11EdgeS004G012082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082E2AtanShifted.lo = N3.frac (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b8187e471cfd42b8
  have hBridge10 : q11EdgeS004G012082E2AtanShifted.hi = N3.frac (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f03ac28ed2a25504
  have hBridge11 : q11EdgeS004G012082E2AtanPositive.lo = N3.frac (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_801b18bf9cee051a
  have hBridge12 : q11EdgeS004G012082E2AtanPositive.hi = N3.frac (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d6b9d6950332159
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G012082E2AtanShifted.lo = q11EdgeS004G012082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G012082E2AtanShifted.hi = q11EdgeS004G012082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G012082E2AtanValue_exact : atanI q11EdgeS004G012082E2AtanArgument = q11EdgeS004G012082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082E2AtanArgument q11EdgeS004G012082E2AtanMagnitude q11EdgeS004G012082E2AtanPositive q11EdgeS004G012082E2AtanValue
    q11EdgeS004G012082E2AtanMagnitude_exact q11EdgeS004G012082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E2AtanArgument = N3.frac (834372777562375519121) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (834372777562375519121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 834372777562375519121 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082E2AtanPositive.lo = N3.frac (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_801b18bf9cee051a
  have hBridge10 : q11EdgeS004G012082E2AtanPositive.hi = N3.frac (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d6b9d6950332159
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (236350096248 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164098091501014287863188878681276470845794342772344501127287376747751600137822176380021876679904124746896315083788715435070392701088486772809648848949596412719415689216 rfl
  have hInt13 : (47230277027076687240952302442069677874796954985172525000000967448829314957973396228964625262394822291709162337553771690168454959298670160599264681373115050330806840441 : Int) * 1099511627776 < ((236350096248 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55619351388023009109598695093775367033026912440692413701541881449631009198328358554851855214619306254501191341779661640438129274651420745349477679050403587280584310783 rfl
  have hBridge14 : (rdn q11EdgeS004G012082E2AtanPositive.lo) = N3.frac (236350096248) 1099511627776 := root129_rdn_cert (236350096248 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((236350096250 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164098092584097242575041160151009928928659092057715228846452359364789219028785524433518092766973593984128811386008229337106506503912880854950882099539279388302662172671 rfl
  have hInt17 : (47230277027276519092132036019520211373469244424265459121162644590899712344110170439343190996047225895320466125827634357586405293589419026294473179446431527659605562247 : Int) * 1099511627776 ≤ (236350096250 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55619350304940054397746413624041908950162163155321685982376898832593390307365010501355639127549837017268695039560147738402015471827026663208244428460720611697337827328 rfl
  have hBridge18 : (rup q11EdgeS004G012082E2AtanPositive.hi) = N3.frac (236350096250) 1099511627776 := root129_rup_cert (236350096250 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082E2AtanValue.lo = N3.frac (29543762031) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G012082E2AtanValue.hi = N3.frac (118175048125) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (236350096248 : Int) * 137438953472 = (29543762031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082E2AtanPositive.lo) = q11EdgeS004G012082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (236350096250 : Int) * 549755813888 = (118175048125 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082E2AtanPositive.hi) = q11EdgeS004G012082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082E2 : EV := ⟨⟨((-60515446581 : Rat) / 1099511627776), ((-30257723289 : Rat) / 549755813888)⟩, ⟨((-386049722349 : Rat) / 1099511627776), ((-96512430587 : Rat) / 274877906944)⟩, ⟨((29543762031 : Rat) / 137438953472), ((118175048125 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G012082E2AtU_exact : edge q11EdgeS004G012082E2U q11EdgeS004G012082Y = q11EdgeS004G012082E2 := by
  refine q11Edge082_exact q11EdgeS004G012082E2U q11EdgeS004G012082Y q11EdgeS004G012082E2LogArgument q11EdgeS004G012082E2AtanArgument q11EdgeS004G012082E2LogValue q11EdgeS004G012082E2AtanValue q11EdgeS004G012082E2
    q11EdgeS004G012082E2LogArgument_exact q11EdgeS004G012082E2AtanArgument_exact q11EdgeS004G012082E2LogValue_exact q11EdgeS004G012082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082E2U = N3.frac (834372777562375519121) (5556984104937970645000) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (5556984104937970645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5556984104937970644999 rfl
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (834372777562375519121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 834372777562375519121 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082E2LogValue.lo = N3.frac (-386049722349) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G012082E2LogValue.hi = N3.frac (-96512430587) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-386049722349 : Int) * (1099511627776 : Int) = (-386049722349 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.lo) = N3.frac (-386049722349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-96512430587 : Int) * (274877906944 : Int) = (-96512430587 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.hi) = N3.frac (-96512430587) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082E2AtanValue.lo = N3.frac (29543762031) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G012082E2AtanValue.hi = N3.frac (118175048125) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-386049722349 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1485561350125 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1485561350125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (48879749109965652027152437084160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (834372777562375519121 : Int) * (-1485561350125 : Int) * (48879749109965652027152437084160 : Int) = (-9916095599544871060701124105921 : Int) * 5556984104937970645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.lo) - (1 : Rat))) = N3.frac (-9916095599544871060701124105921) (48879749109965652027152437084160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1193353249755020801444151296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (29543762031 : Int) * (1193353249755020801444151296 : Int) = (176411831092441016849765625 : Int) * 1111396820987594129 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082E2AtanValue.lo) = N3.frac (176411831092441016849765625) (1193353249755020801444151296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (48879749109965652027152437084160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1193353249755020801444151296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (48879749109965652027152437084160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9916095599544871060701124105921 : Int) * 1193353249755020801444151296 + (176411831092441016849765625 : Int) * 48879749109965652027152437084160) * (48879749109965652027152437084160 : Int) = (-2690266997998487010534724105921 : Int) * 48879749109965652027152437084160 * 1193353249755020801444151296 := rfl
  have hBridge57 : ((q11EdgeS004G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E2AtanValue.lo)) = N3.frac (-2690266997998487010534724105921) (48879749109965652027152437084160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-96512430587 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-371390337531 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.hi) - (1 : Rat)) = N3.frac (-371390337531) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (89852479981554507402853744640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (834372777562375519121 : Int) * (-371390337531 : Int) * (89852479981554507402853744640000 : Int) = (-18228116910915801614854090260603 : Int) * 5556984104937970645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.hi) - (1 : Rat))) = N3.frac (-18228116910915801614854090260603) (89852479981554507402853744640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (118175048125 : Int) * (4773412999020083205776605184 : Int) = (705647324375735271435546875 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082E2AtanValue.hi) = N3.frac (705647324375735271435546875) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (89852479981554507402853744640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1527492159686426625848513658880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18228116910915801614854090260603 : Int) * 4773412999020083205776605184 + (705647324375735271435546875 : Int) * 89852479981554507402853744640000) * (1527492159686426625848513658880000 : Int) = (-84070843685333340593144534430251 : Int) * 89852479981554507402853744640000 * 4773412999020083205776605184 := rfl
  have hBridge77 : ((q11EdgeS004G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E2AtanValue.hi)) = N3.frac (-84070843685333340593144534430251) (1527492159686426625848513658880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (48879749109965652027152437084160 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-60515446581 : Int) * 48879749109965652027152437084160 ≤ (-2690266997998487010534724105921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35439323055751106038182931595264 rfl
  have hInt80 : (-2690266997998487010534724105921 : Int) * 1099511627776 < ((-60515446581 : Int)+1) * 48879749109965652027152437084160 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13440426054214545988969505488895 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E2AtanValue.lo))) = N3.frac (-60515446581) 1099511627776 := root129_rdn_cert (-60515446581 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1527492159686426625848513658880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-60515446578 : Int)-1) * 1527492159686426625848513658880000 < (-84070843685333340593144534430251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382775815206784472661515225268223 rfl
  have hInt84 : (-84070843685333340593144534430251 : Int) * 1099511627776 ≤ (-60515446578 : Int) * 1527492159686426625848513658880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1144716344479642153186998433611776 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E2AtanValue.hi))) = N3.frac (-60515446578) 1099511627776 := root129_rup_cert (-60515446578 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082E2.g.lo = N3.frac (-60515446581) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-60515446581 : Int) * 1099511627776 = (-60515446581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E2AtanValue.lo))) = q11EdgeS004G012082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082E2.g.hi = N3.frac (-30257723289) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-60515446578 : Int) * 549755813888 = (-30257723289 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082E2AtanValue.hi))) = q11EdgeS004G012082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082E2.l.lo = N3.frac (-386049722349) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-386049722349 : Int) * 1099511627776 = (-386049722349 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.lo) = q11EdgeS004G012082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082E2.l.hi = N3.frac (-96512430587) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-96512430587 : Int) * 274877906944 = (-96512430587 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082E2LogValue.hi) = q11EdgeS004G012082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082E2.a.lo = N3.frac (29543762031) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (29543762031 : Int) * 137438953472 = (29543762031 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G012082E2AtanValue.lo = q11EdgeS004G012082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082E2.a.hi = N3.frac (118175048125) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (118175048125 : Int) * 549755813888 = (118175048125 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G012082E2AtanValue.hi = q11EdgeS004G012082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082E2_exact : edge (q11EdgeS004G012082X - 2) q11EdgeS004G012082Y = q11EdgeS004G012082E2 := by
  rw [q11EdgeS004G012082E2U_exact]
  exact q11EdgeS004G012082E2AtU_exact

end Li2Lean.P0.Q11Data
end
