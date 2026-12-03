/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P05U : Rat := ((3828182970079282365557 : Rat) / 2500309237144671902500)
def q11EdgeS000G014082P05LogArgument : Rat := ((14659039028680970513050154622068313779920249 : Rat) / 6251546281350971157331156744372969506250000)
def q11EdgeS000G014082P05AtanArgument : Rat := ((3828182970079282365557 : Rat) / 63672413775000000000)
theorem q11EdgeS000G014082P05U_exact : q11EdgeS000G014082X - pinnedEdge 5 = q11EdgeS000G014082P05U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (28 : Int) * 5000618474289343805000) * (2500309237144671902500 : Int) = (3828182970079282365557 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 5) = N3.frac (3828182970079282365557) (2500309237144671902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P05U = N3.frac (3828182970079282365557) (2500309237144671902500) := rfl
  have hInt9 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3828182970079282365557 : Int) * 2500309237144671902500 = (3828182970079282365557 : Int) * 2500309237144671902500 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 5) = q11EdgeS000G014082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P05LogArgument_exact : q11EdgeS000G014082P05U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P05LogArgument := by
  have hBridge1 : q11EdgeS000G014082P05U = N3.frac (3828182970079282365557) (2500309237144671902500) := rfl
  have hInt2 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3828182970079282365557 : Int) * (3828182970079282365557 : Int) * (6251546281350971157331156744372969506250000 : Int) = (14654984852405035703299529622068313779920249 : Int) * 2500309237144671902500 * 2500309237144671902500 := rfl
  have hBridge6 : (q11EdgeS000G014082P05U * q11EdgeS000G014082P05U) = N3.frac (14654984852405035703299529622068313779920249) (6251546281350971157331156744372969506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05U ^ 2) = (q11EdgeS000G014082P05U * q11EdgeS000G014082P05U) := pow_two q11EdgeS000G014082P05U
  have hBridge8 : (q11EdgeS000G014082P05U ^ 2) = N3.frac (14654984852405035703299529622068313779920249) (6251546281350971157331156744372969506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14654984852405035703299529622068313779920249 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 6251546281350971157331156744372969506250000) * (6251546281350971157331156744372969506250000 : Int) = (14659039028680970513050154622068313779920249 : Int) * 6251546281350971157331156744372969506250000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P05U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (14659039028680970513050154622068313779920249) (6251546281350971157331156744372969506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P05LogArgument = N3.frac (14659039028680970513050154622068313779920249) (6251546281350971157331156744372969506250000) := rfl
  have hInt23 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14659039028680970513050154622068313779920249 : Int) * 6251546281350971157331156744372969506250000 = (14659039028680970513050154622068313779920249 : Int) * 6251546281350971157331156744372969506250000 := rfl
  have hBridge26 : ((q11EdgeS000G014082P05U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P05AtanArgument_exact : q11EdgeS000G014082P05U / q11EdgeS000G014082Y = q11EdgeS000G014082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P05U = N3.frac (3828182970079282365557) (2500309237144671902500) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3828182970079282365557 : Int) * 1000123694857868761 * (63672413775000000000 : Int) = (3828182970079282365557 : Int) * 2500309237144671902500 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P05U / q11EdgeS000G014082Y) = N3.frac (3828182970079282365557) (63672413775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P05AtanArgument = N3.frac (3828182970079282365557) (63672413775000000000) := rfl
  have hInt10 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3828182970079282365557 : Int) * 63672413775000000000 = (3828182970079282365557 : Int) * 63672413775000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P05U / q11EdgeS000G014082Y) = q11EdgeS000G014082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P05LogK : Int := 1
def q11EdgeS000G014082P05LogDown : Rat := ((1289103778383 : Rat) / 1099511627776)
def q11EdgeS000G014082P05LogUp : Rat := ((80568986149 : Rat) / 68719476736)
def q11EdgeS000G014082P05LogY : Rat := ((189592150607 : Rat) / 2388615406159)
theorem q11EdgeS000G014082P05LogK_exact : logRed q11EdgeS000G014082P05LogArgument = q11EdgeS000G014082P05LogK := by
  have hBridge1 : q11EdgeS000G014082P05LogArgument = N3.frac (14659039028680970513050154622068313779920249) (6251546281350971157331156744372969506250000) := rfl
  have hInt2 : (6251546281350971157331156744372969506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1922607091830069893462215311194567644392249 : Int) * 14659039028680970513050154622068313779920249 + (-4508256218150445993237966215750568293157887 : Int) * 6251546281350971157331156744372969506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P05LogArgument.num = (14659039028680970513050154622068313779920249 : Int) ∧ q11EdgeS000G014082P05LogArgument.den = (6251546281350971157331156744372969506250000 : Nat) := N3.canonical hInt2 (1922607091830069893462215311194567644392249) (-4508256218150445993237966215750568293157887) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14659039028680970513050154622068313779920249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14659039028680970513050154622068313779920249 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14659039028680970513050154622068313779920249 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6251546281350971157331156744372969506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6251546281350971157331156744372969506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6251546281350971157331156744372969506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12503092562701942314662313488745939012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14659039028680970513050154622068313779920249 : Int) * 1 * (12503092562701942314662313488745939012500000 : Int) = (14659039028680970513050154622068313779920249 : Int) * 6251546281350971157331156744372969506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P05LogArgument / pow2z (1 : Int)) = N3.frac (14659039028680970513050154622068313779920249) (12503092562701942314662313488745939012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12503092562701942314662313488745939012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12503092562701942314662313488745939012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14659039028680970513050154622068313779920249 : Int) * 3 ≤ (4 : Int) * 12503092562701942314662313488745939012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6035253164764857719498790088778814710239253 rfl
  have hBridge42 : (q11EdgeS000G014082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12503092562701942314662313488745939012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12503092562701942314662313488745939012499999 rfl
  have hInt45 : (2 : Int) * 12503092562701942314662313488745939012500000 ≤ (14659039028680970513050154622068313779920249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18970931960639026909825836888713063314760747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14659039028680970513050154622068313779920249 : Int) - (Nat.log2 6251546281350971157331156744372969506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G014082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G014082P05LogDown_exact : rdn (q11EdgeS000G014082P05LogArgument / pow2z q11EdgeS000G014082P05LogK) = q11EdgeS000G014082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogArgument = N3.frac (14659039028680970513050154622068313779920249) (6251546281350971157331156744372969506250000) := rfl
  have hInt10 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12503092562701942314662313488745939012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14659039028680970513050154622068313779920249 : Int) * 1 * (12503092562701942314662313488745939012500000 : Int) = (14659039028680970513050154622068313779920249 : Int) * 6251546281350971157331156744372969506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P05LogArgument / pow2z q11EdgeS000G014082P05LogK) = N3.frac (14659039028680970513050154622068313779920249) (12503092562701942314662313488745939012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12503092562701942314662313488745939012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289103778383 : Int) * 12503092562701942314662313488745939012500000 ≤ (14659039028680970513050154622068313779920249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5467661715136340160405246670610534665736224 rfl
  have hInt18 : (14659039028680970513050154622068313779920249 : Int) * 1099511627776 < ((1289103778383 : Int)+1) * 12503092562701942314662313488745939012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7035430847565602154257066818135404346763775 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P05LogArgument / pow2z q11EdgeS000G014082P05LogK)) = N3.frac (1289103778383) 1099511627776 := root129_rdn_cert (1289103778383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P05LogDown = N3.frac (1289103778383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289103778383 : Int) * 1099511627776 = (1289103778383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P05LogArgument / pow2z q11EdgeS000G014082P05LogK)) = q11EdgeS000G014082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P05LogUp_exact : rup (q11EdgeS000G014082P05LogArgument / pow2z q11EdgeS000G014082P05LogK) = q11EdgeS000G014082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogArgument = N3.frac (14659039028680970513050154622068313779920249) (6251546281350971157331156744372969506250000) := rfl
  have hInt10 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12503092562701942314662313488745939012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14659039028680970513050154622068313779920249 : Int) * 1 * (12503092562701942314662313488745939012500000 : Int) = (14659039028680970513050154622068313779920249 : Int) * 6251546281350971157331156744372969506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P05LogArgument / pow2z q11EdgeS000G014082P05LogK) = N3.frac (14659039028680970513050154622068313779920249) (12503092562701942314662313488745939012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12503092562701942314662313488745939012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289103778384 : Int)-1) * 12503092562701942314662313488745939012500000 < (14659039028680970513050154622068313779920249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5467661715136340160405246670610534665736223 rfl
  have hInt18 : (14659039028680970513050154622068313779920249 : Int) * 1099511627776 ≤ (1289103778384 : Int) * 12503092562701942314662313488745939012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7035430847565602154257066818135404346763776 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P05LogArgument / pow2z q11EdgeS000G014082P05LogK)) = N3.frac (1289103778384) 1099511627776 := root129_rup_cert (1289103778384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P05LogUp = N3.frac (80568986149) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289103778384 : Int) * 68719476736 = (80568986149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P05LogArgument / pow2z q11EdgeS000G014082P05LogK)) = q11EdgeS000G014082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P05LogY_exact : logCoordinate q11EdgeS000G014082P05LogDown = q11EdgeS000G014082P05LogY := by
  have hBridge1 : q11EdgeS000G014082P05LogDown = N3.frac (1289103778383) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289103778383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189592150607 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P05LogDown - (1 : Rat)) = N3.frac (189592150607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289103778383 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388615406159 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P05LogDown + (1 : Rat)) = N3.frac (2388615406159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189592150607 : Int) * 1099511627776 * (2388615406159 : Int) = (189592150607 : Int) * 1099511627776 * (2388615406159 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P05LogDown - (1 : Rat)) / (q11EdgeS000G014082P05LogDown + (1 : Rat))) = N3.frac (189592150607) (2388615406159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P05LogDown = ((q11EdgeS000G014082P05LogDown - (1 : Rat)) / (q11EdgeS000G014082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P05LogDown = N3.frac (189592150607) (2388615406159) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt23 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189592150607 : Int) * 2388615406159 = (189592150607 : Int) * 2388615406159 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P05LogDown = q11EdgeS000G014082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P05LogH0 : Rat := ((20993268680961084842065865139494313407311276601869090082465032697874827870730802868941750004639864099111174154831110104020538348 : Rat) / 20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465)
def q11EdgeS000G014082P05LogH1 : Rat := ((1228563985868892437407516390611800303618446911802411039502914634808699589316686870209102090735861127267 : Rat) / 3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265)
def q11EdgeS000G014082P05LogH2 : Rat := ((129291557583861160118571138477347391821050992790486850789880468195927030453088 : Rat) / 643547508921623097276652493944475585858021935637653467399140065921942107697065)
def q11EdgeS000G014082P05LogH3 : Rat := ((3238574638930953718833236936768761883720093097044015 : Rat) / 22558912047282776092556976742376893458612288640697973)
def q11EdgeS000G014082P05LogH4 : Rat := ((63083825796087456220682132 : Rat) / 564842872295472328978194819)
def q11EdgeS000G014082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P05LogP1 : Rat := ((35945183571787370468449 : Rat) / 5705483558540124535133281)
def q11EdgeS000G014082P05LogP2 : Rat := ((1292056222009492664095187089557343597704465601 : Rat) / 32552542636771682673242390681640538901316433824961)
def q11EdgeS000G014082P05LogP3 : Rat := ((46443198085201271228265399934781389212039652778972457252318576322849 : Rat) / 185727996802777228651270561022936677015302145927172717864109687134759627041)
def q11EdgeS000G014082P05LogP4 : Rat := ((1669409280833443395415175069304898096537511518943555921086884339621808171544485376992291201 : Rat) / 1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521)
def q11EdgeS000G014082P05LogP5 : Rat := ((60007223056003658291718944148660980982651274691034110440543368591327011240832290580238444674958109460593190817249 : Rat) / 6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401)
def q11EdgeS000G014082P05LogP6 : Rat := ((2156970648381243026271322950352923743418118899138765422103505570279773731432350797810326208183704705501974970664085497575375990279476801 : Rat) / 34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681)
theorem q11EdgeS000G014082P05LogH6_exact : hsum (q11EdgeS000G014082P05LogY ^ 2) 6 0 = q11EdgeS000G014082P05LogH6 := by
  have hBridge1 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt2 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge6 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge8 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P05LogH5_exact : hsum (q11EdgeS000G014082P05LogY ^ 2) 5 1 = q11EdgeS000G014082P05LogH5 := by
  have hBridge1 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt2 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge6 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge8 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35945183571787370468449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5705483558540124535133281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH6)) = q11EdgeS000G014082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 5 0 q11EdgeS000G014082P05LogH6 q11EdgeS000G014082P05LogH5 q11EdgeS000G014082P05LogH6_exact hBridge32
theorem q11EdgeS000G014082P05LogH4_exact : hsum (q11EdgeS000G014082P05LogY ^ 2) 4 2 = q11EdgeS000G014082P05LogH4 := by
  have hBridge1 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt2 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge6 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge8 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogH4 = N3.frac (63083825796087456220682132) (564842872295472328978194819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62760319143941369886466091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35945183571787370468449 : Int) * (1 : Int) * (62760319143941369886466091 : Int) = (35945183571787370468449 : Int) * 5705483558540124535133281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH5) = N3.frac (35945183571787370468449) (62760319143941369886466091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62760319143941369886466091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564842872295472328978194819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62760319143941369886466091 + (35945183571787370468449 : Int) * 9) * (564842872295472328978194819 : Int) = (63083825796087456220682132 : Int) * 9 * 62760319143941369886466091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH5)) = N3.frac (63083825796087456220682132) (564842872295472328978194819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564842872295472328978194819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564842872295472328978194819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63083825796087456220682132 : Int) * 564842872295472328978194819 = (63083825796087456220682132 : Int) * 564842872295472328978194819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH5)) = q11EdgeS000G014082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 4 1 q11EdgeS000G014082P05LogH5 q11EdgeS000G014082P05LogH4 q11EdgeS000G014082P05LogH5_exact hBridge32
theorem q11EdgeS000G014082P05LogH3_exact : hsum (q11EdgeS000G014082P05LogY ^ 2) 3 3 = q11EdgeS000G014082P05LogH3 := by
  have hBridge1 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt2 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge6 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge8 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogH3 = N3.frac (3238574638930953718833236936768761883720093097044015) (22558912047282776092556976742376893458612288640697973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P05LogH4 = N3.frac (63083825796087456220682132) (564842872295472328978194819) := rfl
  have hInt19 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564842872295472328978194819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3222701721040396584650996677482413351230326948671139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35945183571787370468449 : Int) * (63083825796087456220682132 : Int) * (3222701721040396584650996677482413351230326948671139 : Int) = (2267559698651019168891465612335504641395164053268 : Int) * 5705483558540124535133281 * 564842872295472328978194819 := rfl
  have hBridge23 : ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH4) = N3.frac (2267559698651019168891465612335504641395164053268) (3222701721040396584650996677482413351230326948671139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3222701721040396584650996677482413351230326948671139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22558912047282776092556976742376893458612288640697973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3222701721040396584650996677482413351230326948671139 + (2267559698651019168891465612335504641395164053268 : Int) * 7) * (22558912047282776092556976742376893458612288640697973 : Int) = (3238574638930953718833236936768761883720093097044015 : Int) * 7 * 3222701721040396584650996677482413351230326948671139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH4)) = N3.frac (3238574638930953718833236936768761883720093097044015) (22558912047282776092556976742376893458612288640697973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22558912047282776092556976742376893458612288640697973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22558912047282776092556976742376893458612288640697973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3238574638930953718833236936768761883720093097044015 : Int) * 22558912047282776092556976742376893458612288640697973 = (3238574638930953718833236936768761883720093097044015 : Int) * 22558912047282776092556976742376893458612288640697973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH4)) = q11EdgeS000G014082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 3 2 q11EdgeS000G014082P05LogH4 q11EdgeS000G014082P05LogH3 q11EdgeS000G014082P05LogH4_exact hBridge32
theorem q11EdgeS000G014082P05LogH2_exact : hsum (q11EdgeS000G014082P05LogY ^ 2) 2 4 = q11EdgeS000G014082P05LogH2 := by
  have hBridge1 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt2 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge6 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge8 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogH2 = N3.frac (129291557583861160118571138477347391821050992790486850789880468195927030453088) (643547508921623097276652493944475585858021935637653467399140065921942107697065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P05LogH3 = N3.frac (3238574638930953718833236936768761883720093097044015) (22558912047282776092556976742376893458612288640697973) := rfl
  have hInt19 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22558912047282776092556976742376893458612288640697973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128709501784324619455330498788895117171604387127530693479828013184388421539413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35945183571787370468449 : Int) * (3238574638930953718833236936768761883720093097044015 : Int) * (128709501784324619455330498788895117171604387127530693479828013184388421539413 : Int) = (116411159907308132648127937690454929889321132591231462010491002307721782735 : Int) * 5705483558540124535133281 * 22558912047282776092556976742376893458612288640697973 := rfl
  have hBridge23 : ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH3) = N3.frac (116411159907308132648127937690454929889321132591231462010491002307721782735) (128709501784324619455330498788895117171604387127530693479828013184388421539413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128709501784324619455330498788895117171604387127530693479828013184388421539413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (643547508921623097276652493944475585858021935637653467399140065921942107697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128709501784324619455330498788895117171604387127530693479828013184388421539413 + (116411159907308132648127937690454929889321132591231462010491002307721782735 : Int) * 5) * (643547508921623097276652493944475585858021935637653467399140065921942107697065 : Int) = (129291557583861160118571138477347391821050992790486850789880468195927030453088 : Int) * 5 * 128709501784324619455330498788895117171604387127530693479828013184388421539413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH3)) = N3.frac (129291557583861160118571138477347391821050992790486850789880468195927030453088) (643547508921623097276652493944475585858021935637653467399140065921942107697065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (643547508921623097276652493944475585858021935637653467399140065921942107697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (643547508921623097276652493944475585858021935637653467399140065921942107697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129291557583861160118571138477347391821050992790486850789880468195927030453088 : Int) * 643547508921623097276652493944475585858021935637653467399140065921942107697065 = (129291557583861160118571138477347391821050992790486850789880468195927030453088 : Int) * 643547508921623097276652493944475585858021935637653467399140065921942107697065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH3)) = q11EdgeS000G014082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 2 3 q11EdgeS000G014082P05LogH3 q11EdgeS000G014082P05LogH2 q11EdgeS000G014082P05LogH3_exact hBridge32
theorem q11EdgeS000G014082P05LogH1_exact : hsum (q11EdgeS000G014082P05LogY ^ 2) 1 5 = q11EdgeS000G014082P05LogH1 := by
  have hBridge1 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt2 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge6 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge8 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogH1 = N3.frac (1228563985868892437407516390611800303618446911802411039502914634808699589316686870209102090735861127267) (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P05LogH2 = N3.frac (129291557583861160118571138477347391821050992790486850789880468195927030453088) (643547508921623097276652493944475585858021935637653467399140065921942107697065) := rfl
  have hInt19 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (643547508921623097276652493944475585858021935637653467399140065921942107697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35945183571787370468449 : Int) * (129291557583861160118571138477347391821050992790486850789880468195927030453088 : Int) * (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 : Int) = (4647408771634206981700369319035449377833182182478896665476901931867227254069297975698917387278620512 : Int) * 5705483558540124535133281 * 643547508921623097276652493944475585858021935637653467399140065921942107697065 := rfl
  have hBridge23 : ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH2) = N3.frac (4647408771634206981700369319035449377833182182478896665476901931867227254069297975698917387278620512) (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 + (4647408771634206981700369319035449377833182182478896665476901931867227254069297975698917387278620512 : Int) * 3) * (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 : Int) = (1228563985868892437407516390611800303618446911802411039502914634808699589316686870209102090735861127267 : Int) * 3 * 3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH2)) = N3.frac (1228563985868892437407516390611800303618446911802411039502914634808699589316686870209102090735861127267) (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1228563985868892437407516390611800303618446911802411039502914634808699589316686870209102090735861127267 : Int) * 3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 = (1228563985868892437407516390611800303618446911802411039502914634808699589316686870209102090735861127267 : Int) * 3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH2)) = q11EdgeS000G014082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 1 4 q11EdgeS000G014082P05LogH2 q11EdgeS000G014082P05LogH1 q11EdgeS000G014082P05LogH2_exact hBridge32
theorem q11EdgeS000G014082P05LogH0_exact : hsum (q11EdgeS000G014082P05LogY ^ 2) 0 6 = q11EdgeS000G014082P05LogH0 := by
  have hBridge1 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt2 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge6 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge8 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P05LogH0 = N3.frac (20993268680961084842065865139494313407311276601869090082465032697874827870730802868941750004639864099111174154831110104020538348) (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P05LogH1 = N3.frac (1228563985868892437407516390611800303618446911802411039502914634808699589316686870209102090735861127267) (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265) := rfl
  have hInt19 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35945183571787370468449 : Int) * (1228563985868892437407516390611800303618446911802411039502914634808699589316686870209102090735861127267 : Int) * (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 : Int) = (44160958001744123602139964450470852503948268657423008270032900904842192145890803560332419463389615068141668809356626997098883 : Int) * 5705483558540124535133281 * 3671749731291774691277448063878294562721841188859796428512313198630497086187852716700209520045747520265 := rfl
  have hBridge23 : ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH1) = N3.frac (44160958001744123602139964450470852503948268657423008270032900904842192145890803560332419463389615068141668809356626997098883) (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 + (44160958001744123602139964450470852503948268657423008270032900904842192145890803560332419463389615068141668809356626997098883 : Int) * 1) * (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 : Int) = (20993268680961084842065865139494313407311276601869090082465032697874827870730802868941750004639864099111174154831110104020538348 : Int) * 1 * 20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH1)) = N3.frac (20993268680961084842065865139494313407311276601869090082465032697874827870730802868941750004639864099111174154831110104020538348) (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20993268680961084842065865139494313407311276601869090082465032697874827870730802868941750004639864099111174154831110104020538348 : Int) * 20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 = (20993268680961084842065865139494313407311276601869090082465032697874827870730802868941750004639864099111174154831110104020538348 : Int) * 20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P05LogY ^ 2) * q11EdgeS000G014082P05LogH1)) = q11EdgeS000G014082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 0 5 q11EdgeS000G014082P05LogH1 q11EdgeS000G014082P05LogH0 q11EdgeS000G014082P05LogH1_exact hBridge32
theorem q11EdgeS000G014082P05LogP0_exact : (q11EdgeS000G014082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P05LogP0 := by
  have hBridge1 : q11EdgeS000G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P05LogP1_exact : (q11EdgeS000G014082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P05LogP1 := by
  have hBridge1 : q11EdgeS000G014082P05LogP1 = N3.frac (35945183571787370468449) (5705483558540124535133281) := rfl
  have hBridge2 : q11EdgeS000G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt4 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge8 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge10 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35945183571787370468449 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 1 * 5705483558540124535133281 := rfl
  have hBridge15 : (q11EdgeS000G014082P05LogP0 * (q11EdgeS000G014082P05LogY ^ 2)) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35945183571787370468449 : Int) * 5705483558540124535133281 = (35945183571787370468449 : Int) * 5705483558540124535133281 := rfl
  have hBridge19 : (q11EdgeS000G014082P05LogP0 * (q11EdgeS000G014082P05LogY ^ 2)) = q11EdgeS000G014082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 0 q11EdgeS000G014082P05LogP0 q11EdgeS000G014082P05LogP1 q11EdgeS000G014082P05LogP0_exact hBridge19
theorem q11EdgeS000G014082P05LogP2_exact : (q11EdgeS000G014082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P05LogP2 := by
  have hBridge1 : q11EdgeS000G014082P05LogP2 = N3.frac (1292056222009492664095187089557343597704465601) (32552542636771682673242390681640538901316433824961) := rfl
  have hBridge2 : q11EdgeS000G014082P05LogP1 = N3.frac (35945183571787370468449) (5705483558540124535133281) := rfl
  have hBridge3 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt4 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge8 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge10 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge9.trans hBridge8
  have hInt11 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32552542636771682673242390681640538901316433824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35945183571787370468449 : Int) * (35945183571787370468449 : Int) * (32552542636771682673242390681640538901316433824961 : Int) = (1292056222009492664095187089557343597704465601 : Int) * 5705483558540124535133281 * 5705483558540124535133281 := rfl
  have hBridge15 : (q11EdgeS000G014082P05LogP1 * (q11EdgeS000G014082P05LogY ^ 2)) = N3.frac (1292056222009492664095187089557343597704465601) (32552542636771682673242390681640538901316433824961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32552542636771682673242390681640538901316433824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32552542636771682673242390681640538901316433824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1292056222009492664095187089557343597704465601 : Int) * 32552542636771682673242390681640538901316433824961 = (1292056222009492664095187089557343597704465601 : Int) * 32552542636771682673242390681640538901316433824961 := rfl
  have hBridge19 : (q11EdgeS000G014082P05LogP1 * (q11EdgeS000G014082P05LogY ^ 2)) = q11EdgeS000G014082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 1 q11EdgeS000G014082P05LogP1 q11EdgeS000G014082P05LogP2 q11EdgeS000G014082P05LogP1_exact hBridge19
theorem q11EdgeS000G014082P05LogP3_exact : (q11EdgeS000G014082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P05LogP3 := by
  have hBridge1 : q11EdgeS000G014082P05LogP3 = N3.frac (46443198085201271228265399934781389212039652778972457252318576322849) (185727996802777228651270561022936677015302145927172717864109687134759627041) := rfl
  have hBridge2 : q11EdgeS000G014082P05LogP2 = N3.frac (1292056222009492664095187089557343597704465601) (32552542636771682673242390681640538901316433824961) := rfl
  have hBridge3 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt4 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge8 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge10 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge9.trans hBridge8
  have hInt11 : (32552542636771682673242390681640538901316433824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185727996802777228651270561022936677015302145927172717864109687134759627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1292056222009492664095187089557343597704465601 : Int) * (35945183571787370468449 : Int) * (185727996802777228651270561022936677015302145927172717864109687134759627041 : Int) = (46443198085201271228265399934781389212039652778972457252318576322849 : Int) * 32552542636771682673242390681640538901316433824961 * 5705483558540124535133281 := rfl
  have hBridge15 : (q11EdgeS000G014082P05LogP2 * (q11EdgeS000G014082P05LogY ^ 2)) = N3.frac (46443198085201271228265399934781389212039652778972457252318576322849) (185727996802777228651270561022936677015302145927172717864109687134759627041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185727996802777228651270561022936677015302145927172717864109687134759627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185727996802777228651270561022936677015302145927172717864109687134759627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46443198085201271228265399934781389212039652778972457252318576322849 : Int) * 185727996802777228651270561022936677015302145927172717864109687134759627041 = (46443198085201271228265399934781389212039652778972457252318576322849 : Int) * 185727996802777228651270561022936677015302145927172717864109687134759627041 := rfl
  have hBridge19 : (q11EdgeS000G014082P05LogP2 * (q11EdgeS000G014082P05LogY ^ 2)) = q11EdgeS000G014082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 2 q11EdgeS000G014082P05LogP2 q11EdgeS000G014082P05LogP3 q11EdgeS000G014082P05LogP2_exact hBridge19
theorem q11EdgeS000G014082P05LogP4_exact : (q11EdgeS000G014082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P05LogP4 := by
  have hBridge1 : q11EdgeS000G014082P05LogP4 = N3.frac (1669409280833443395415175069304898096537511518943555921086884339621808171544485376992291201) (1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521) := rfl
  have hBridge2 : q11EdgeS000G014082P05LogP3 = N3.frac (46443198085201271228265399934781389212039652778972457252318576322849) (185727996802777228651270561022936677015302145927172717864109687134759627041) := rfl
  have hBridge3 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt4 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge8 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge10 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge9.trans hBridge8
  have hInt11 : (185727996802777228651270561022936677015302145927172717864109687134759627041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46443198085201271228265399934781389212039652778972457252318576322849 : Int) * (35945183571787370468449 : Int) * (1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521 : Int) = (1669409280833443395415175069304898096537511518943555921086884339621808171544485376992291201 : Int) * 185727996802777228651270561022936677015302145927172717864109687134759627041 * 5705483558540124535133281 := rfl
  have hBridge15 : (q11EdgeS000G014082P05LogP3 * (q11EdgeS000G014082P05LogY ^ 2)) = N3.frac (1669409280833443395415175069304898096537511518943555921086884339621808171544485376992291201) (1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1669409280833443395415175069304898096537511518943555921086884339621808171544485376992291201 : Int) * 1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521 = (1669409280833443395415175069304898096537511518943555921086884339621808171544485376992291201 : Int) * 1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521 := rfl
  have hBridge19 : (q11EdgeS000G014082P05LogP3 * (q11EdgeS000G014082P05LogY ^ 2)) = q11EdgeS000G014082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 3 q11EdgeS000G014082P05LogP3 q11EdgeS000G014082P05LogP4 q11EdgeS000G014082P05LogP3_exact hBridge19
theorem q11EdgeS000G014082P05LogP5_exact : (q11EdgeS000G014082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P05LogP5 := by
  have hBridge1 : q11EdgeS000G014082P05LogP5 = N3.frac (60007223056003658291718944148660980982651274691034110440543368591327011240832290580238444674958109460593190817249) (6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401) := rfl
  have hBridge2 : q11EdgeS000G014082P05LogP4 = N3.frac (1669409280833443395415175069304898096537511518943555921086884339621808171544485376992291201) (1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521) := rfl
  have hBridge3 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt4 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge8 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge10 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge9.trans hBridge8
  have hInt11 : (1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1669409280833443395415175069304898096537511518943555921086884339621808171544485376992291201 : Int) * (35945183571787370468449 : Int) * (6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401 : Int) = (60007223056003658291718944148660980982651274691034110440543368591327011240832290580238444674958109460593190817249 : Int) * 1059668032118838294740966252201528012329535696640633889902543491668253127326941620981301448786651521 * 5705483558540124535133281 := rfl
  have hBridge15 : (q11EdgeS000G014082P05LogP4 * (q11EdgeS000G014082P05LogY ^ 2)) = N3.frac (60007223056003658291718944148660980982651274691034110440543368591327011240832290580238444674958109460593190817249) (6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60007223056003658291718944148660980982651274691034110440543368591327011240832290580238444674958109460593190817249 : Int) * 6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401 = (60007223056003658291718944148660980982651274691034110440543368591327011240832290580238444674958109460593190817249 : Int) * 6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401 := rfl
  have hBridge19 : (q11EdgeS000G014082P05LogP4 * (q11EdgeS000G014082P05LogY ^ 2)) = q11EdgeS000G014082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 4 q11EdgeS000G014082P05LogP4 q11EdgeS000G014082P05LogP5 q11EdgeS000G014082P05LogP4_exact hBridge19
theorem q11EdgeS000G014082P05LogP6_exact : (q11EdgeS000G014082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P05LogP6 := by
  have hBridge1 : q11EdgeS000G014082P05LogP6 = N3.frac (2156970648381243026271322950352923743418118899138765422103505570279773731432350797810326208183704705501974970664085497575375990279476801) (34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681) := rfl
  have hBridge2 : q11EdgeS000G014082P05LogP5 = N3.frac (60007223056003658291718944148660980982651274691034110440543368591327011240832290580238444674958109460593190817249) (6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401) := rfl
  have hBridge3 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hInt4 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge8 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge10 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge9.trans hBridge8
  have hInt11 : (6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60007223056003658291718944148660980982651274691034110440543368591327011240832290580238444674958109460593190817249 : Int) * (35945183571787370468449 : Int) * (34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681 : Int) = (2156970648381243026271322950352923743418118899138765422103505570279773731432350797810326208183704705501974970664085497575375990279476801 : Int) * 6045918534764600495949127034644687606005000961965849083461760403165941032780638402707479822561753097847917023382901436370401 * 5705483558540124535133281 := rfl
  have hBridge15 : (q11EdgeS000G014082P05LogP5 * (q11EdgeS000G014082P05LogY ^ 2)) = N3.frac (2156970648381243026271322950352923743418118899138765422103505570279773731432350797810326208183704705501974970664085497575375990279476801) (34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2156970648381243026271322950352923743418118899138765422103505570279773731432350797810326208183704705501974970664085497575375990279476801 : Int) * 34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681 = (2156970648381243026271322950352923743418118899138765422103505570279773731432350797810326208183704705501974970664085497575375990279476801 : Int) * 34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681 := rfl
  have hBridge19 : (q11EdgeS000G014082P05LogP5 * (q11EdgeS000G014082P05LogY ^ 2)) = q11EdgeS000G014082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05LogY ^ 2) 5 q11EdgeS000G014082P05LogP5 q11EdgeS000G014082P05LogP6 q11EdgeS000G014082P05LogP5_exact hBridge19
def q11EdgeS000G014082P05LogPositive : QI := ⟨((468517465751 : Rat) / 549755813888), ((937034931503 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P05LogPositive_exact : logPos q11EdgeS000G014082P05LogArgument q11EdgeS000G014082P05LogK = q11EdgeS000G014082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P05LogArgument q11EdgeS000G014082P05LogK q11EdgeS000G014082P05LogDown q11EdgeS000G014082P05LogUp q11EdgeS000G014082P05LogY q11EdgeS000G014082P05LogH0 q11EdgeS000G014082P05LogP6 q11EdgeS000G014082P05LogPositive
    q11EdgeS000G014082P05LogDown_exact q11EdgeS000G014082P05LogUp_exact q11EdgeS000G014082P05LogY_exact q11EdgeS000G014082P05LogH0_exact q11EdgeS000G014082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P05LogDown = N3.frac (1289103778383) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082P05LogUp = N3.frac (80568986149) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G014082P05LogY = N3.frac (189592150607) (2388615406159) := rfl
  have hBridge7 : q11EdgeS000G014082P05LogH0 = N3.frac (20993268680961084842065865139494313407311276601869090082465032697874827870730802868941750004639864099111174154831110104020538348) (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465) := rfl
  have hBridge8 : q11EdgeS000G014082P05LogP6 = N3.frac (2156970648381243026271322950352923743418118899138765422103505570279773731432350797810326208183704705501974970664085497575375990279476801) (34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289103778383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289103778382 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388615406159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388615406158 rfl
  have hInt15 : (0 : Int) * 2388615406159 ≤ (189592150607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189592150607 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G014082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189592150607 : Int) * (20993268680961084842065865139494313407311276601869090082465032697874827870730802868941750004639864099111174154831110104020538348 : Int) * (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 : Int) = (3980158957493990230883056312540756931339018888430999704612760529066663894501795504682431949589824063074698105199345763490461342695234977236 : Int) * 2388615406159 * 20949107722959340718463725175043842554807328333211667074194999796969985678584912065381417585176474484043032486021753477023439465 := rfl
  have hBridge21 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0) = N3.frac (3980158957493990230883056312540756931339018888430999704612760529066663894501795504682431949589824063074698105199345763490461342695234977236) (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3980158957493990230883056312540756931339018888430999704612760529066663894501795504682431949589824063074698105199345763490461342695234977236 : Int) * (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 : Int) = (7960317914987980461766112625081513862678037776861999409225521058133327789003591009364863899179648126149396210398691526980922685390469954472 : Int) * 1 * 50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) = N3.frac (7960317914987980461766112625081513862678037776861999409225521058133327789003591009364863899179648126149396210398691526980922685390469954472) (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82395022812756666871207167329559378437125690076531204591948513571570438992423855612651668452536966376068624410989590250917466262147636454904737702978226109579279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189592150607 : Int) * (2156970648381243026271322950352923743418118899138765422103505570279773731432350797810326208183704705501974970664085497575375990279476801 : Int) * (82395022812756666871207167329559378437125690076531204591948513571570438992423855612651668452536966376068624410989590250917466262147636454904737702978226109579279 : Int) = (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207 : Int) * 2388615406159 * 34494888796372428468119807146185813850051901437988528264272753157295457567861754743853330672298396286561160780450214381153448097430649414229418415681 := rfl
  have hBridge31 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) = N3.frac (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207) (82395022812756666871207167329559378437125690076531204591948513571570438992423855612651668452536966376068624410989590250917466262147636454904737702978226109579279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388615406159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189592150607 : Int) * (189592150607 : Int) * (5705483558540124535133281 : Int) = (35945183571787370468449 : Int) * 2388615406159 * 2388615406159 := rfl
  have hBridge36 : (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) = N3.frac (35945183571787370468449) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G014082P05LogY ^ 2) = (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogY) := pow_two q11EdgeS000G014082P05LogY
  have hBridge38 : (q11EdgeS000G014082P05LogY ^ 2) = N3.frac (35945183571787370468449) (5705483558540124535133281) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5705483558540124535133281 - (35945183571787370468449 : Int) * 1) * (5705483558540124535133281 : Int) = (5669538374968337164664832 : Int) * 1 * 5705483558540124535133281 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2)) = N3.frac (5669538374968337164664832) (5705483558540124535133281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82395022812756666871207167329559378437125690076531204591948513571570438992423855612651668452536966376068624410989590250917466262147636454904737702978226109579279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5705483558540124535133281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81875924967671654520938581752927259519675071063289287246538855161556755991212892546782305957316485910305403197424564155541516904666434348875059642773972858175488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5669538374968337164664832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207 : Int) * 5705483558540124535133281 * (81875924967671654520938581752927259519675071063289287246538855161556755991212892546782305957316485910305403197424564155541516904666434348875059642773972858175488 : Int) = (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207 : Int) * 82395022812756666871207167329559378437125690076531204591948513571570438992423855612651668452536966376068624410989590250917466262147636454904737702978226109579279 * (5669538374968337164664832 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))) = N3.frac (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207) (81875924967671654520938581752927259519675071063289287246538855161556755991212892546782305957316485910305403197424564155541516904666434348875059642773972858175488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81875924967671654520938581752927259519675071063289287246538855161556755991212892546782305957316485910305403197424564155541516904666434348875059642773972858175488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207 : Int) * (40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744 : Int) = (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207 : Int) * 1 * 81875924967671654520938581752927259519675071063289287246538855161556755991212892546782305957316485910305403197424564155541516904666434348875059642773972858175488 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2)))) = N3.frac (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207) (40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G014082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G014082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G014082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G014082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((80568986149 : Int) * 1099511627776 - (1289103778383 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G014082P05LogUp - q11EdgeS000G014082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289103778383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289103778383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289103778383 : Int) = (1 : Int) * 1099511627776 * (1289103778383 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G014082P05LogUp - q11EdgeS000G014082P05LogDown) / q11EdgeS000G014082P05LogDown) = N3.frac (1) (1289103778383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7960317914987980461766112625081513862678037776861999409225521058133327789003591009364863899179648126149396210398691526980922685390469954472 : Int) * 40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744 - (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207 : Int) * 50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935) * (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) = (7521887982661577111596077613995246853458028405982213611280890603215379753217472904808585564682819015061490939140289006385193788832632388541961573264960896836975699 : Int) * 50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 * 40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) = N3.frac (7521887982661577111596077613995246853458028405982213611280890603215379753217472904808585564682819015061490939140289006385193788832632388541961573264960896836975699) (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G014082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7521887982661577111596077613995246853458028405982213611280890603215379753217472904808585564682819015061490939140289006385193788832632388541961573264960896836975699 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320) * (4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 : Int) = (3842945710525497190898324483073384425813983262833839999271276313724818525733918100514331875708692204405056393487921108853010945255305705321654027964767490806980903260260146933219 : Int) * 47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) + ((q11EdgeS000G014082P05LogK : Rat) * L2.lo)) = N3.frac (3842945710525497190898324483073384425813983262833839999271276313724818525733918100514331875708692204405056393487921108853010945255305705321654027964767490806980903260260146933219) (4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7960317914987980461766112625081513862678037776861999409225521058133327789003591009364863899179648126149396210398691526980922685390469954472 : Int) * 40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744 + (408944704022775068590701118448447102164914223298149856499491754823146284415604622290511972281764178448745020174089704462235218083718333676354568207 : Int) * 50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935) * (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) = (7521887982662521773862370224403691373041644318788214563136709329383893579171114372725585611360310097717461814392505607381795936049940151895734962615753275889533869 : Int) * 50039361452345169279676097779495501354683154784624054637345776628006384879185512961420334328467489577394148006032882171629713332054124664935 * 40937962483835827260469290876463629759837535531644643623269427580778377995606446273391152978658242955152701598712282077770758452333217174437529821386986429087744 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) = N3.frac (7521887982662521773862370224403691373041644318788214563136709329383893579171114372725585611360310097717461814392505607381795936049940151895734962615753275889533869) (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289103778383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7521887982662521773862370224403691373041644318788214563136709329383893579171114372725585611360310097717461814392505607381795936049940151895734962615753275889533869 : Int) * 1289103778383 + (1 : Int) * 47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320) * (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) = (7521887982699201013704596667421895996817359543995252488895355300724235723318059837171075222331835976441754761939663576719429188679746415837371682221138284182356909 : Int) * 47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 * 1289103778383 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) + ((q11EdgeS000G014082P05LogUp - q11EdgeS000G014082P05LogDown) / q11EdgeS000G014082P05LogDown)) = N3.frac (7521887982699201013704596667421895996817359543995252488895355300724235723318059837171075222331835976441754761939663576719429188679746415837371682221138284182356909) (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G014082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7521887982699201013704596667421895996817359543995252488895355300724235723318059837171075222331835976441754761939663576719429188679746415837371682221138284182356909 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320) * (4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 : Int) = (3842945710529085285815221532032685375277367239672462509226403748555284370220675676619286469770919683083381150538409088832281572295560938427812793277784597166639769851113072169501 : Int) * 47283346668830380485842030962315492372612353539049563384876188855799026584925445445766781690350270613201370346512685799825226012444865836475346943701969325596344320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) + ((q11EdgeS000G014082P05LogUp - q11EdgeS000G014082P05LogDown) / q11EdgeS000G014082P05LogDown)) + ((q11EdgeS000G014082P05LogK : Rat) * L2.hi)) = N3.frac (3842945710529085285815221532032685375277367239672462509226403748555284370220675676619286469770919683083381150538409088832281572295560938427812793277784597166639769851113072169501) (4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937034931502 : Int) * 4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 ≤ (3842945710525497190898324483073384425813983262833839999271276313724818525733918100514331875708692204405056393487921108853010945255305705321654027964767490806980903260260146933219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195779172975748960061833125170246679018692748528572960247219383388331263658185880238977210187724671542461250728833534174816626529994266934071511136645799771419527764557057490944 rfl
  have hInt114 : (3842945710525497190898324483073384425813983262833839999271276313724818525733918100514331875708692204405056393487921108853010945255305705321654027964767490806980903260260146933219 : Int) * 1099511627776 < ((937034931502 : Int)+1) * 4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4313512158203906161344915738270790725290804468559131067393713544296359839793108584422314073453162647373990236479788997699384767784282031252740598209931780260580472235442942509055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) + ((q11EdgeS000G014082P05LogK : Rat) * L2.lo))) = N3.frac (937034931502) 1099511627776 := root129_rdn_cert (937034931502 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937034931503 : Int)-1) * 4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 < (3842945710529085285815221532032685375277367239672462509226403748555284370220675676619286469770919683083381150538409088832281572295560938427812793277784597166639769851113072169501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4140931255668014708313586844717876762168811134885503548208078651393629043117013416168016528188911384884232732858779408430049057584942926939876286378487905151343146520208291659775 rfl
  have hInt118 : (3842945710529085285815221532032685375277367239672462509226403748555284370220675676619286469770919683083381150538409088832281572295560938427812793277784597166639769851113072169501 : Int) * 1099511627776 ≤ (937034931503 : Int) * 4509291331179655121406748863441037404309497217087704027640932927684691103451294464661291283640887318916451487208622531874201394314276298186812109346577580032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368360075511640413093162018723160642140686082202200479432854276291062060334281048493274755451975934032218754349843123444152336729333371246935822968089674880656853479791708340224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) + ((q11EdgeS000G014082P05LogUp - q11EdgeS000G014082P05LogDown) / q11EdgeS000G014082P05LogDown)) + ((q11EdgeS000G014082P05LogK : Rat) * L2.hi))) = N3.frac (937034931503) 1099511627776 := root129_rup_cert (937034931503 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G014082P05LogPositive.lo = N3.frac (468517465751) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G014082P05LogPositive.hi = N3.frac (937034931503) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937034931502 : Int) * 549755813888 = (468517465751 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) + ((q11EdgeS000G014082P05LogK : Rat) * L2.lo))) = q11EdgeS000G014082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937034931503 : Int) * 1099511627776 = (937034931503 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P05LogY * q11EdgeS000G014082P05LogP6) / ((1 : Rat) - (q11EdgeS000G014082P05LogY ^ 2))))) + ((q11EdgeS000G014082P05LogUp - q11EdgeS000G014082P05LogDown) / q11EdgeS000G014082P05LogDown)) + ((q11EdgeS000G014082P05LogK : Rat) * L2.hi))) = q11EdgeS000G014082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G014082P05LogValue : QI := ⟨((468517465751 : Rat) / 549755813888), ((937034931503 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P05LogValue_exact : logI q11EdgeS000G014082P05LogArgument = q11EdgeS000G014082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P05LogArgument q11EdgeS000G014082P05LogK q11EdgeS000G014082P05LogPositive q11EdgeS000G014082P05LogValue q11EdgeS000G014082P05LogK_exact q11EdgeS000G014082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P05LogArgument = N3.frac (14659039028680970513050154622068313779920249) (6251546281350971157331156744372969506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6251546281350971157331156744372969506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251546281350971157331156744372969506249999 rfl
  have hInt7 : (0 : Int) * 6251546281350971157331156744372969506250000 < (14659039028680970513050154622068313779920249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14659039028680970513050154622068313779920248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P05LogPositive.lo = N3.frac (468517465751) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G014082P05LogPositive.hi = N3.frac (937034931503) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082P05LogValue.lo = N3.frac (468517465751) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G014082P05LogValue.hi = N3.frac (937034931503) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468517465751 : Int) * 549755813888 = (468517465751 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G014082P05LogPositive.lo = q11EdgeS000G014082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937034931503 : Int) * 1099511627776 = (937034931503 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082P05LogPositive.hi = q11EdgeS000G014082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P05AtanMagnitude : Rat := ((3828182970079282365557 : Rat) / 63672413775000000000)
def q11EdgeS000G014082P05AtanReduced : Rat := ((63672413775000000000 : Rat) / 3828182970079282365557)
def q11EdgeS000G014082P05AtanRatio : Rat := ((63672413775000000000 : Rat) / 3828182970079282365557)
def q11EdgeS000G014082P05AtanDown : Rat := ((9143836627 : Rat) / 549755813888)
def q11EdgeS000G014082P05AtanUp : Rat := ((18287673255 : Rat) / 1099511627776)
def q11EdgeS000G014082P05AtanIndex : Nat := 0
theorem q11EdgeS000G014082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P05AtanArgument = q11EdgeS000G014082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P05AtanArgument = N3.frac (3828182970079282365557) (63672413775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63672413775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63672413774999999999 rfl
  have hInt5 : (0 : Int) * 63672413775000000000 ≤ (3828182970079282365557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828182970079282365557 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P05AtanMagnitude = N3.frac (3828182970079282365557) (63672413775000000000) := rfl
  have hInt8 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828182970079282365557 : Int) * 63672413775000000000 = (3828182970079282365557 : Int) * 63672413775000000000 := rfl
  have hBridge11 : q11EdgeS000G014082P05AtanArgument = q11EdgeS000G014082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P05AtanMagnitude = q11EdgeS000G014082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P05AtanMagnitude = N3.frac (3828182970079282365557) (63672413775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63672413775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63672413774999999999 rfl
  have hInt5 : (1 : Int) * 63672413775000000000 < (3828182970079282365557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3764510556304282365556 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63672413775000000000 * (3828182970079282365557 : Int) = (63672413775000000000 : Int) * 1 * (3828182970079282365557 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P05AtanMagnitude) = N3.frac (63672413775000000000) (3828182970079282365557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P05AtanReduced = N3.frac (63672413775000000000) (3828182970079282365557) := rfl
  have hInt14 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63672413775000000000 : Int) * 3828182970079282365557 = (63672413775000000000 : Int) * 3828182970079282365557 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P05AtanMagnitude) = q11EdgeS000G014082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P05AtanIndex_exact : atIdx q11EdgeS000G014082P05AtanReduced = q11EdgeS000G014082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P05AtanReduced = N3.frac (63672413775000000000) (3828182970079282365557) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3828182970079282365557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828182970079282365556 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63672413775000000000 : Int) * 8 < (1 : Int) * 3828182970079282365557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318803659879282365556 rfl
  have hBridge13 : q11EdgeS000G014082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P05AtanIndex]
theorem q11EdgeS000G014082P05AtanRatio_exact : (q11EdgeS000G014082P05AtanReduced - (q11EdgeS000G014082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P05AtanReduced * ((q11EdgeS000G014082P05AtanIndex : Rat) / 4)) = q11EdgeS000G014082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P05AtanReduced = N3.frac (63672413775000000000) (3828182970079282365557) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63672413775000000000 : Int) * 1 - (0 : Int) * 3828182970079282365557) * (3828182970079282365557 : Int) = (63672413775000000000 : Int) * 3828182970079282365557 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P05AtanReduced - ((q11EdgeS000G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (63672413775000000000) (3828182970079282365557) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63672413775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3828182970079282365557 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P05AtanReduced * ((q11EdgeS000G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P05AtanReduced * ((q11EdgeS000G014082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63672413775000000000 : Int) * 1 * (3828182970079282365557 : Int) = (63672413775000000000 : Int) * 3828182970079282365557 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P05AtanReduced - ((q11EdgeS000G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P05AtanReduced * ((q11EdgeS000G014082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63672413775000000000) (3828182970079282365557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P05AtanRatio = N3.frac (63672413775000000000) (3828182970079282365557) := rfl
  have hInt35 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3828182970079282365557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63672413775000000000 : Int) * 3828182970079282365557 = (63672413775000000000 : Int) * 3828182970079282365557 := rfl
  have hBridge38 : ((q11EdgeS000G014082P05AtanReduced - ((q11EdgeS000G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P05AtanReduced * ((q11EdgeS000G014082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P05AtanDown_exact : rdn q11EdgeS000G014082P05AtanRatio = q11EdgeS000G014082P05AtanDown := by
  have hBridge1 : q11EdgeS000G014082P05AtanRatio = N3.frac (63672413775000000000) (3828182970079282365557) := rfl
  have hInt2 : 0 < (3828182970079282365557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18287673254 : Int) * 3828182970079282365557 ≤ (63672413775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840080638289400287522 rfl
  have hInt4 : (63672413775000000000 : Int) * 1099511627776 < ((18287673254 : Int)+1) * 3828182970079282365557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2988102331789882078034 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P05AtanRatio) = N3.frac (18287673254) 1099511627776 := root129_rdn_cert (18287673254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18287673254 : Int) * 549755813888 = (9143836627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P05AtanRatio) = q11EdgeS000G014082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P05AtanUp_exact : rup q11EdgeS000G014082P05AtanRatio = q11EdgeS000G014082P05AtanUp := by
  have hBridge1 : q11EdgeS000G014082P05AtanRatio = N3.frac (63672413775000000000) (3828182970079282365557) := rfl
  have hInt2 : 0 < (3828182970079282365557 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18287673255 : Int)-1) * 3828182970079282365557 < (63672413775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840080638289400287521 rfl
  have hInt4 : (63672413775000000000 : Int) * 1099511627776 ≤ (18287673255 : Int) * 3828182970079282365557 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2988102331789882078035 rfl
  have hBridge5 : (rup q11EdgeS000G014082P05AtanRatio) = N3.frac (18287673255) 1099511627776 := root129_rup_cert (18287673255 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P05AtanUp = N3.frac (18287673255) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18287673255 : Int) * 1099511627776 = (18287673255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P05AtanRatio) = q11EdgeS000G014082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P05AtanH0 : Rat := ((8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G014082P05AtanH1 : Rat := ((9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G014082P05AtanH2 : Rat := ((19127861254471261543501285841733282995610005073178240916135100627986494237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G014082P05AtanH3 : Rat := ((9041096070210824977461661082026088169771781288495 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G014082P05AtanH4 : Rat := ((3323793516205878829807823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G014082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P05AtanP1 : Rat := ((83609748261266737129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G014082P05AtanP2 : Rat := ((6990590004312396172536174914033987162641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G014082P05AtanP3 : Rat := ((584481470458286998295215892652417870611730921461486716397689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G014082P05AtanP4 : Rat := ((48868348608392387138136078733498351516465770554579733144517439502972385786094881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G014082P05AtanP5 : Rat := ((4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G014082P05AtanP6 : Rat := ((341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G014082P05AtanH6_exact : hsum (-q11EdgeS000G014082P05AtanDown ^ 2) 6 0 = q11EdgeS000G014082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge8 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (-83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P05AtanH5_exact : hsum (-q11EdgeS000G014082P05AtanDown ^ 2) 5 1 = q11EdgeS000G014082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge8 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (-83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-83609748261266737129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH6)) = q11EdgeS000G014082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P05AtanDown ^ 2) 5 0 q11EdgeS000G014082P05AtanH6 q11EdgeS000G014082P05AtanH5 q11EdgeS000G014082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7704eb10d8c5b3a3 : q11EdgeS000G014082P05AtanH4 = N3.frac (3323793516205878829807823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanH4_exact : hsum (-q11EdgeS000G014082P05AtanDown ^ 2) 4 2 = q11EdgeS000G014082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge8 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (-83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P05AtanH4 = N3.frac (3323793516205878829807823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7704eb10d8c5b3a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83609748261266737129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-83609748261266737129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH5) = N3.frac (-83609748261266737129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-83609748261266737129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323793516205878829807823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH5)) = N3.frac (3323793516205878829807823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323793516205878829807823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323793516205878829807823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH5)) = q11EdgeS000G014082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P05AtanDown ^ 2) 4 1 q11EdgeS000G014082P05AtanH5 q11EdgeS000G014082P05AtanH4 q11EdgeS000G014082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e41bbe7723dd9c49 : q11EdgeS000G014082P05AtanH3 = N3.frac (9041096070210824977461661082026088169771781288495) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanH3_exact : hsum (-q11EdgeS000G014082P05AtanDown ^ 2) 3 3 = q11EdgeS000G014082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge8 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (-83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P05AtanH3 = N3.frac (9041096070210824977461661082026088169771781288495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e41bbe7723dd9c49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P05AtanH4 = N3.frac (3323793516205878829807823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7704eb10d8c5b3a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-83609748261266737129 : Int) * (3323793516205878829807823 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-277901539162404131948402915130430621328760167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH4) = N3.frac (-277901539162404131948402915130430621328760167) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-277901539162404131948402915130430621328760167 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041096070210824977461661082026088169771781288495 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH4)) = N3.frac (9041096070210824977461661082026088169771781288495) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041096070210824977461661082026088169771781288495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041096070210824977461661082026088169771781288495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH4)) = q11EdgeS000G014082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P05AtanDown ^ 2) 3 2 q11EdgeS000G014082P05AtanH4 q11EdgeS000G014082P05AtanH3 q11EdgeS000G014082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_34b9b439fe5fd938 : q11EdgeS000G014082P05AtanH2 = N3.frac (19127861254471261543501285841733282995610005073178240916135100627986494237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanH2_exact : hsum (-q11EdgeS000G014082P05AtanDown ^ 2) 2 4 = q11EdgeS000G014082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge8 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (-83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P05AtanH2 = N3.frac (19127861254471261543501285841733282995610005073178240916135100627986494237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34b9b439fe5fd938
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P05AtanH3 = N3.frac (9041096070210824977461661082026088169771781288495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e41bbe7723dd9c49
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-83609748261266737129 : Int) * (9041096070210824977461661082026088169771781288495 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-755923766436255053571481699726311716893799535614122955083304077030855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH3) = N3.frac (-755923766436255053571481699726311716893799535614122955083304077030855) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-755923766436255053571481699726311716893799535614122955083304077030855 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127861254471261543501285841733282995610005073178240916135100627986494237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH3)) = N3.frac (19127861254471261543501285841733282995610005073178240916135100627986494237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127861254471261543501285841733282995610005073178240916135100627986494237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127861254471261543501285841733282995610005073178240916135100627986494237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH3)) = q11EdgeS000G014082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P05AtanDown ^ 2) 2 3 q11EdgeS000G014082P05AtanH3 q11EdgeS000G014082P05AtanH2 q11EdgeS000G014082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_49bba4448578bf60 : q11EdgeS000G014082P05AtanH1 = N3.frac (9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanH1_exact : hsum (-q11EdgeS000G014082P05AtanDown ^ 2) 1 5 = q11EdgeS000G014082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge8 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (-83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P05AtanH1 = N3.frac (9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49bba4448578bf60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P05AtanH2 = N3.frac (19127861254471261543501285841733282995610005073178240916135100627986494237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_34b9b439fe5fd938
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-83609748261266737129 : Int) * (19127861254471261543501285841733282995610005073178240916135100627986494237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1599275664262779949106160812474244920761256776591359138537760775459094000981132486380552425573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH2) = N3.frac (-1599275664262779949106160812474244920761256776591359138537760775459094000981132486380552425573) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1599275664262779949106160812474244920761256776591359138537760775459094000981132486380552425573 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH2)) = N3.frac (9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH2)) = q11EdgeS000G014082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P05AtanDown ^ 2) 1 4 q11EdgeS000G014082P05AtanH2 q11EdgeS000G014082P05AtanH1 q11EdgeS000G014082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf6d9ce0aaf35223 : q11EdgeS000G014082P05AtanH0 = N3.frac (8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanH0_exact : hsum (-q11EdgeS000G014082P05AtanDown ^ 2) 0 6 = q11EdgeS000G014082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge8 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (-83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P05AtanH0 = N3.frac (8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf6d9ce0aaf35223
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P05AtanH1 = N3.frac (9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49bba4448578bf60
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-83609748261266737129 : Int) * (9635373484057030755856558177569684709634409537449713130270966368266196309423393224062530425745307 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-805611151405292950324281480308584153621780272666431047808251351230176173028024051439607328173242764654399577874403603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH1) = N3.frac (-805611151405292950324281480308584153621780272666431047808251351230176173028024051439607328173242764654399577874403603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-805611151405292950324281480308584153621780272666431047808251351230176173028024051439607328173242764654399577874403603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH1)) = N3.frac (8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P05AtanDown ^ 2)) * q11EdgeS000G014082P05AtanH1)) = q11EdgeS000G014082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P05AtanDown ^ 2) 0 5 q11EdgeS000G014082P05AtanH1 q11EdgeS000G014082P05AtanH0 q11EdgeS000G014082P05AtanH1_exact hBridge33
theorem q11EdgeS000G014082P05AtanP0_exact : (q11EdgeS000G014082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a0da7d768749e3a : q11EdgeS000G014082P05AtanP1 = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanP1_exact : (q11EdgeS000G014082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P05AtanP1 = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a0da7d768749e3a
  have hBridge2 : q11EdgeS000G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge10 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (83609748261266737129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P05AtanP0 * (q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83609748261266737129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (83609748261266737129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P05AtanP0 * (q11EdgeS000G014082P05AtanDown ^ 2)) = q11EdgeS000G014082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05AtanDown ^ 2) 0 q11EdgeS000G014082P05AtanP0 q11EdgeS000G014082P05AtanP1 q11EdgeS000G014082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2b37dc5e14cac26 : q11EdgeS000G014082P05AtanP2 = N3.frac (6990590004312396172536174914033987162641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanP2_exact : (q11EdgeS000G014082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P05AtanP2 = N3.frac (6990590004312396172536174914033987162641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2b37dc5e14cac26
  have hBridge2 : q11EdgeS000G014082P05AtanP1 = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a0da7d768749e3a
  have hBridge3 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge10 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83609748261266737129 : Int) * (83609748261266737129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6990590004312396172536174914033987162641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P05AtanP1 * (q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (6990590004312396172536174914033987162641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6990590004312396172536174914033987162641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6990590004312396172536174914033987162641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P05AtanP1 * (q11EdgeS000G014082P05AtanDown ^ 2)) = q11EdgeS000G014082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05AtanDown ^ 2) 1 q11EdgeS000G014082P05AtanP1 q11EdgeS000G014082P05AtanP2 q11EdgeS000G014082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aa324895f7acb504 : q11EdgeS000G014082P05AtanP3 = N3.frac (584481470458286998295215892652417870611730921461486716397689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanP3_exact : (q11EdgeS000G014082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P05AtanP3 = N3.frac (584481470458286998295215892652417870611730921461486716397689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aa324895f7acb504
  have hBridge2 : q11EdgeS000G014082P05AtanP2 = N3.frac (6990590004312396172536174914033987162641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2b37dc5e14cac26
  have hBridge3 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge10 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6990590004312396172536174914033987162641 : Int) * (83609748261266737129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (584481470458286998295215892652417870611730921461486716397689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P05AtanP2 * (q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (584481470458286998295215892652417870611730921461486716397689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584481470458286998295215892652417870611730921461486716397689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (584481470458286998295215892652417870611730921461486716397689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P05AtanP2 * (q11EdgeS000G014082P05AtanDown ^ 2)) = q11EdgeS000G014082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05AtanDown ^ 2) 2 q11EdgeS000G014082P05AtanP2 q11EdgeS000G014082P05AtanP3 q11EdgeS000G014082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cac7bb6808925377 : q11EdgeS000G014082P05AtanP4 = N3.frac (48868348608392387138136078733498351516465770554579733144517439502972385786094881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanP4_exact : (q11EdgeS000G014082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P05AtanP4 = N3.frac (48868348608392387138136078733498351516465770554579733144517439502972385786094881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cac7bb6808925377
  have hBridge2 : q11EdgeS000G014082P05AtanP3 = N3.frac (584481470458286998295215892652417870611730921461486716397689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aa324895f7acb504
  have hBridge3 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge10 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584481470458286998295215892652417870611730921461486716397689 : Int) * (83609748261266737129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (48868348608392387138136078733498351516465770554579733144517439502972385786094881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P05AtanP3 * (q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (48868348608392387138136078733498351516465770554579733144517439502972385786094881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48868348608392387138136078733498351516465770554579733144517439502972385786094881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (48868348608392387138136078733498351516465770554579733144517439502972385786094881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P05AtanP3 * (q11EdgeS000G014082P05AtanDown ^ 2)) = q11EdgeS000G014082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05AtanDown ^ 2) 3 q11EdgeS000G014082P05AtanP3 q11EdgeS000G014082P05AtanP4 q11EdgeS000G014082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_223528475cb1e23f : q11EdgeS000G014082P05AtanP5 = N3.frac (4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanP5_exact : (q11EdgeS000G014082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P05AtanP5 = N3.frac (4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_223528475cb1e23f
  have hBridge2 : q11EdgeS000G014082P05AtanP4 = N3.frac (48868348608392387138136078733498351516465770554579733144517439502972385786094881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cac7bb6808925377
  have hBridge3 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge10 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48868348608392387138136078733498351516465770554579733144517439502972385786094881 : Int) * (83609748261266737129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P05AtanP4 * (q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P05AtanP4 * (q11EdgeS000G014082P05AtanDown ^ 2)) = q11EdgeS000G014082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05AtanDown ^ 2) 4 q11EdgeS000G014082P05AtanP4 q11EdgeS000G014082P05AtanP5 q11EdgeS000G014082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_419cec0290b46c94 : q11EdgeS000G014082P05AtanP6 = N3.frac (341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanP6_exact : (q11EdgeS000G014082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P05AtanP6 = N3.frac (341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_419cec0290b46c94
  have hBridge2 : q11EdgeS000G014082P05AtanP5 = N3.frac (4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_223528475cb1e23f
  have hBridge3 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9143836627 : Int) * (9143836627 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83609748261266737129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P05AtanDown ^ 2) = (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanDown) := pow_two q11EdgeS000G014082P05AtanDown
  have hBridge10 : (q11EdgeS000G014082P05AtanDown ^ 2) = N3.frac (83609748261266737129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4085870325091512163535185506320155822202881978901532724730162384988372860713421635821615297679536649 : Int) * (83609748261266737129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P05AtanP5 * (q11EdgeS000G014082P05AtanDown ^ 2)) = N3.frac (341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P05AtanP5 * (q11EdgeS000G014082P05AtanDown ^ 2)) = q11EdgeS000G014082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P05AtanDown ^ 2) 5 q11EdgeS000G014082P05AtanP5 q11EdgeS000G014082P05AtanP6 q11EdgeS000G014082P05AtanP5_exact hBridge19
def q11EdgeS000G014082P05AtanSeries : QI := ⟨((313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Rat) / (45045 * 2 ^ 507)), ((313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G014082P05AtanShifted : QI := ⟨((313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Rat) / (45045 * 2 ^ 507)), ((313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G014082P05AtanPositive : QI := ⟨((559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721 : Rat) / (859165191650390625 * 2 ^ 507)), ((559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G014082P05AtanValue : QI := ⟨((427205709755 : Rat) / 274877906944), ((854411419511 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_839881ac3edff16d : q11EdgeS000G014082P05AtanSeries.lo = N3.frac (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c474a55bb5d26b0 : q11EdgeS000G014082P05AtanSeries.hi = N3.frac (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanSeries_exact : atser q11EdgeS000G014082P05AtanRatio = q11EdgeS000G014082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P05AtanRatio q11EdgeS000G014082P05AtanDown q11EdgeS000G014082P05AtanUp q11EdgeS000G014082P05AtanH0 q11EdgeS000G014082P05AtanP6 q11EdgeS000G014082P05AtanSeries
    q11EdgeS000G014082P05AtanDown_exact q11EdgeS000G014082P05AtanUp_exact q11EdgeS000G014082P05AtanH0_exact q11EdgeS000G014082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P05AtanDown = N3.frac (9143836627) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G014082P05AtanUp = N3.frac (18287673255) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P05AtanH0 = N3.frac (8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cf6d9ce0aaf35223
  have hBridge7 : q11EdgeS000G014082P05AtanP6 = N3.frac (341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_419cec0290b46c94
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9143836627 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9143836627 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9143836627 : Int) * (8736983282961034417164675651127539213260861200345751022036405293974301083874193401135788077355105649740623423552565112557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (79889547752225811517477958709355066906593426749284663259119166854458916647454648681387122422229524325552945510094079336001074225239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanH0) = N3.frac (79889547752225811517477958709355066906593426749284663259119166854458916647454648681387122422229524325552945510094079336001074225239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9143836627 : Int) * (341618589309081417100977530616134006637114686443497695616320319575223291110529191110244289920278177894659037356804540721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3123704569388449285412982501951820007028710367501674595166607077096271810959940323026534533090646513062005053459710627124592788067 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanP6) = N3.frac (3123704569388449285412982501951820007028710367501674595166607077096271810959940323026534533090646513062005053459710627124592788067) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3123704569388449285412982501951820007028710367501674595166607077096271810959940323026534533090646513062005053459710627124592788067 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3123704569388449285412982501951820007028710367501674595166607077096271810959940323026534533090646513062005053459710627124592788067 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanP6) / (13 : Rat)) = N3.frac (3123704569388449285412982501951820007028710367501674595166607077096271810959940323026534533090646513062005053459710627124592788067) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((79889547752225811517477958709355066906593426749284663259119166854458916647454648681387122422229524325552945510094079336001074225239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3123704569388449285412982501951820007028710367501674595166607077096271810959940323026534533090646513062005053459710627124592788067 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanH0) - ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanP6) / (13 : Rat))) = N3.frac (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((79889547752225811517477958709355066906593426749284663259119166854458916647454648681387122422229524325552945510094079336001074225239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3123704569388449285412982501951820007028710367501674595166607077096271810959940323026534533090646513062005053459710627124592788067 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (313886745233755346459008126810402198694233493415197812423863147051078767556808996434523938423238816773757112197149525709565383938664762841872737836682874363 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanH0) + ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanP6) / (13 : Rat))) = N3.frac (313886745233755346459008126810402198694233493415197812423863147051078767556808996434523938423238816773757112197149525709565383938664762841872737836682874363) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18287673255 : Int) * 549755813888 - (9143836627 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G014082P05AtanUp - q11EdgeS000G014082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((313886745233755346459008126810402198694233493415197812423863147051078767556808996434523938423238816773757112197149525709565383938664762841872737836682874363 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanH0) + ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P05AtanUp - q11EdgeS000G014082P05AtanDown)) = N3.frac (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P05AtanSeries.lo = N3.frac (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_839881ac3edff16d
  have hBridge52 : q11EdgeS000G014082P05AtanSeries.hi = N3.frac (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c474a55bb5d26b0
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanH0) - ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanP6) / (13 : Rat))) = q11EdgeS000G014082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanH0) + ((q11EdgeS000G014082P05AtanDown * q11EdgeS000G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P05AtanUp - q11EdgeS000G014082P05AtanDown)) = q11EdgeS000G014082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3fce80625e433326 : q11EdgeS000G014082P05AtanShifted.lo = N3.frac (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ed629d56c9a932a : q11EdgeS000G014082P05AtanShifted.hi = N3.frac (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanShifted_exact : atanS q11EdgeS000G014082P05AtanReduced = q11EdgeS000G014082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P05AtanReduced q11EdgeS000G014082P05AtanRatio q11EdgeS000G014082P05AtanIndex q11EdgeS000G014082P05AtanSeries q11EdgeS000G014082P05AtanShifted
    q11EdgeS000G014082P05AtanIndex_exact q11EdgeS000G014082P05AtanRatio_exact q11EdgeS000G014082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P05AtanSeries.lo = N3.frac (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_839881ac3edff16d
  have hBridge5 : q11EdgeS000G014082P05AtanSeries.hi = N3.frac (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c474a55bb5d26b0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P05AtanSeries.lo) = N3.frac (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P05AtanSeries.hi) = N3.frac (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P05AtanShifted.lo = N3.frac (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fce80625e433326
  have hBridge17 : q11EdgeS000G014082P05AtanShifted.hi = N3.frac (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ed629d56c9a932a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P05AtanSeries.lo) = q11EdgeS000G014082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P05AtanSeries.hi) = q11EdgeS000G014082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4427c1500731ea45 : q11EdgeS000G014082P05AtanPositive.lo = N3.frac (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6133055cafef67d0 : q11EdgeS000G014082P05AtanPositive.hi = N3.frac (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P05AtanPositive_exact : atanP q11EdgeS000G014082P05AtanMagnitude = q11EdgeS000G014082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P05AtanMagnitude q11EdgeS000G014082P05AtanReduced q11EdgeS000G014082P05AtanShifted q11EdgeS000G014082P05AtanPositive
    q11EdgeS000G014082P05AtanReduced_exact q11EdgeS000G014082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P05AtanMagnitude = N3.frac (3828182970079282365557) (63672413775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63672413775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63672413774999999999 rfl
  have hInt7 : (1 : Int) * 63672413775000000000 < (3828182970079282365557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3764510556304282365556 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P05AtanShifted.lo = N3.frac (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fce80625e433326
  have hBridge24 : q11EdgeS000G014082P05AtanShifted.hi = N3.frac (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8ed629d56c9a932a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (313886745250920771684714165636401227895409418249480722987381656022081053353479512788910698965025827078016755244133705899062913397688866121227418111539056123 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P05AtanShifted.hi) = N3.frac (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (313886745233755346458986479537736336740685581446459286311214438088231980951864491847479661259588864387318538312835207529229864243644287047226764408661570053 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P05AtanShifted.lo) = N3.frac (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P05AtanPositive.lo = N3.frac (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4427c1500731ea45
  have hBridge46 : q11EdgeS000G014082P05AtanPositive.hi = N3.frac (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6133055cafef67d0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P05AtanShifted.hi) = q11EdgeS000G014082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P05AtanShifted.lo) = q11EdgeS000G014082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P05AtanValue_exact : atanI q11EdgeS000G014082P05AtanArgument = q11EdgeS000G014082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P05AtanArgument q11EdgeS000G014082P05AtanMagnitude q11EdgeS000G014082P05AtanPositive q11EdgeS000G014082P05AtanValue
    q11EdgeS000G014082P05AtanMagnitude_exact q11EdgeS000G014082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P05AtanArgument = N3.frac (3828182970079282365557) (63672413775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63672413775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63672413774999999999 rfl
  have hInt7 : (0 : Int) * 63672413775000000000 ≤ (3828182970079282365557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828182970079282365557 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P05AtanPositive.lo = N3.frac (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4427c1500731ea45
  have hBridge10 : q11EdgeS000G014082P05AtanPositive.hi = N3.frac (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6133055cafef67d0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708822839020 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41895813786932309424491969764515193824240855175970992012597579384913079728081402496239577399181528818429512916717964187901680853576008613186443530169425742201263275114496 rfl
  have hInt13 : (559476292937822633718122209129930664004788676902454095289401621286752107696589252520563219339195823341845122948324551676674470565619816131589229774877320716489042229788721 : Int) * 1099511627776 < ((1708822839020 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 318089244642466397935723191108529737356419889365068689242956277245678587408267633941057544936805660534260161610933264812611481551476255864565469373305774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P05AtanPositive.lo) = N3.frac (1708822839020) 1099511627776 := root129_rdn_cert (1708822839020 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708822839022 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41895815766425073479882760553286518200456918138076608808831451469749938287054075174611294824734283491814333667282721200844722992315756954866099104859967210190240871350271 rfl
  have hInt17 : (559476292938150038223281503434884833962845319052091793026439095883744893695976439164812198138924751802891666713753924924498272201236522652606517527951728425405816931024847 : Int) * 1099511627776 ≤ (1708822839022 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 318089242662973633880332400319758412980203826402963072446722405160841728849294961262685827511252905860875340860368507799668439412736507522885813798615232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G014082P05AtanPositive.hi) = N3.frac (1708822839022) 1099511627776 := root129_rup_cert (1708822839022 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P05AtanValue.lo = N3.frac (427205709755) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G014082P05AtanValue.hi = N3.frac (854411419511) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708822839020 : Int) * 274877906944 = (427205709755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P05AtanPositive.lo) = q11EdgeS000G014082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708822839022 : Int) * 549755813888 = (854411419511 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P05AtanPositive.hi) = q11EdgeS000G014082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P05 : EV := ⟨⟨((-922588372727 : Rat) / 1099511627776), ((-922588372725 : Rat) / 1099511627776)⟩, ⟨((468517465751 : Rat) / 1099511627776), ((937034931503 : Rat) / 2199023255552)⟩, ⟨((427205709755 : Rat) / 274877906944), ((854411419511 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G014082P05AtU_exact : edge q11EdgeS000G014082P05U q11EdgeS000G014082Y = q11EdgeS000G014082P05 := by
  refine q11Edge082_exact q11EdgeS000G014082P05U q11EdgeS000G014082Y q11EdgeS000G014082P05LogArgument q11EdgeS000G014082P05AtanArgument q11EdgeS000G014082P05LogValue q11EdgeS000G014082P05AtanValue q11EdgeS000G014082P05
    q11EdgeS000G014082P05LogArgument_exact q11EdgeS000G014082P05AtanArgument_exact q11EdgeS000G014082P05LogValue_exact q11EdgeS000G014082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P05U = N3.frac (3828182970079282365557) (2500309237144671902500) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (2500309237144671902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500309237144671902499 rfl
  have hInt18 : (0 : Int) * 2500309237144671902500 ≤ (3828182970079282365557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828182970079282365557 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P05LogValue.lo = N3.frac (468517465751) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G014082P05LogValue.hi = N3.frac (937034931503) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468517465751 : Int) * (1099511627776 : Int) = (468517465751 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.lo) = N3.frac (468517465751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937034931503 : Int) * (2199023255552 : Int) = (937034931503 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.hi) = N3.frac (937034931503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P05AtanValue.lo = N3.frac (427205709755) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G014082P05AtanValue.hi = N3.frac (854411419511) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468517465751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630994162025 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.lo) - (1 : Rat)) = N3.frac (-630994162025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (109964763171052280236929030553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3828182970079282365557 : Int) * (-630994162025 : Int) * (109964763171052280236929030553600 : Int) = (-96622444211342096962719957494917 : Int) * 2500309237144671902500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.lo) - (1 : Rat))) = N3.frac (-96622444211342096962719957494917) (109964763171052280236929030553600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147749280684614848377520128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (427205709755 : Int) * (2147749280684614848377520128 : Int) = (85003808495509105859765625 : Int) * 1000123694857868761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P05AtanValue.lo) = N3.frac (85003808495509105859765625) (2147749280684614848377520128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (109964763171052280236929030553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147749280684614848377520128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (109964763171052280236929030553600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-96622444211342096962719957494917 : Int) * 2147749280684614848377520128 + (85003808495509105859765625 : Int) * 109964763171052280236929030553600) * (109964763171052280236929030553600 : Int) = (-92270249216372030742699957494917 : Int) * 109964763171052280236929030553600 * 2147749280684614848377520128 := rfl
  have hBridge57 : ((q11EdgeS000G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P05AtanValue.lo)) = N3.frac (-92270249216372030742699957494917) (109964763171052280236929030553600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937034931503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261988324049 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1261988324049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (323425774032506706579203031040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3828182970079282365557 : Int) * (-1261988324049 : Int) * (323425774032506706579203031040000 : Int) = (-284183659444898627362701093669429 : Int) * 2500309237144671902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.hi) - (1 : Rat))) = N3.frac (-284183659444898627362701093669429) (323425774032506706579203031040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (854411419511 : Int) * (4295498561369229696755040256 : Int) = (170007616991217188012578125 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P05AtanValue.hi) = N3.frac (170007616991217188012578125) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (323425774032506706579203031040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498238158552614011846451527680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-284183659444898627362701093669429 : Int) * 4295498561369229696755040256 + (170007616991217188012578125 : Int) * 323425774032506706579203031040000) * (5498238158552614011846451527680000 : Int) = (-4613512460814518664509818592380293 : Int) * 323425774032506706579203031040000 * 4295498561369229696755040256 := rfl
  have hBridge77 : ((q11EdgeS000G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P05AtanValue.hi)) = N3.frac (-4613512460814518664509818592380293) (5498238158552614011846451527680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (109964763171052280236929030553600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-922588372727 : Int) * 109964763171052280236929030553600 ≤ (-92270249216372030742699957494917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100663624926391815829286035652608 rfl
  have hInt80 : (-92270249216372030742699957494917 : Int) * 1099511627776 < ((-922588372727 : Int)+1) * 109964763171052280236929030553600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9301138244660464407642994900991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P05AtanValue.lo))) = N3.frac (-922588372727) 1099511627776 := root129_rdn_cert (-922588372727 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498238158552614011846451527680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-922588372725 : Int)-1) * 5498238158552614011846451527680000 < (-4613512460814518664509818592380293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4024109013879919857202959201861631 rfl
  have hInt84 : (-4613512460814518664509818592380293 : Int) * 1099511627776 ≤ (-922588372725 : Int) * 5498238158552614011846451527680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1474129144672694154643492325818368 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P05AtanValue.hi))) = N3.frac (-922588372725) 1099511627776 := root129_rup_cert (-922588372725 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P05.g.lo = N3.frac (-922588372727) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-922588372727 : Int) * 1099511627776 = (-922588372727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P05AtanValue.lo))) = q11EdgeS000G014082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P05.g.hi = N3.frac (-922588372725) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-922588372725 : Int) * 1099511627776 = (-922588372725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P05AtanValue.hi))) = q11EdgeS000G014082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P05.l.lo = N3.frac (468517465751) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468517465751 : Int) * 1099511627776 = (468517465751 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.lo) = q11EdgeS000G014082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P05.l.hi = N3.frac (937034931503) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937034931503 : Int) * 2199023255552 = (937034931503 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P05LogValue.hi) = q11EdgeS000G014082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P05.a.lo = N3.frac (427205709755) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (427205709755 : Int) * 274877906944 = (427205709755 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G014082P05AtanValue.lo = q11EdgeS000G014082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P05.a.hi = N3.frac (854411419511) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (854411419511 : Int) * 549755813888 = (854411419511 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G014082P05AtanValue.hi = q11EdgeS000G014082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P05_exact : edge (q11EdgeS000G014082X - pinnedEdge 5) q11EdgeS000G014082Y = q11EdgeS000G014082P05 := by
  rw [q11EdgeS000G014082P05U_exact]
  exact q11EdgeS000G014082P05AtU_exact

end Li2Lean.P0.Q11Data
end
