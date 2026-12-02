/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G037.Coordinates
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
def q11EdgeS004G037082P05U : Rat := ((2828353789427565291173 : Rat) / 3475562046988328822500)
def q11EdgeS004G037082P05LogArgument : Rat := ((20789447484698006289031522687209852271715929 : Rat) / 12079531542465702405874535531384236506250000)
def q11EdgeS004G037082P05AtanArgument : Rat := ((2828353789427565291173 : Rat) / 3576291700425000000000)
theorem q11EdgeS004G037082P05U_exact : q11EdgeS004G037082X - pinnedEdge 5 = q11EdgeS004G037082P05U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (28 : Int) * 6951124093976657645000) * (3475562046988328822500 : Int) = (2828353789427565291173 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 5) = N3.frac (2828353789427565291173) (3475562046988328822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P05U = N3.frac (2828353789427565291173) (3475562046988328822500) := rfl
  have hInt9 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2828353789427565291173 : Int) * 3475562046988328822500 = (2828353789427565291173 : Int) * 3475562046988328822500 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 5) = q11EdgeS004G037082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P05LogArgument_exact : q11EdgeS004G037082P05U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P05LogArgument := by
  have hBridge1 : q11EdgeS004G037082P05U = N3.frac (2828353789427565291173) (3475562046988328822500) := rfl
  have hInt2 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2828353789427565291173 : Int) * (2828353789427565291173 : Int) * (12079531542465702405874535531384236506250000 : Int) = (7999585158169268343850897687209852271715929 : Int) * 3475562046988328822500 * 3475562046988328822500 := rfl
  have hBridge6 : (q11EdgeS004G037082P05U * q11EdgeS004G037082P05U) = N3.frac (7999585158169268343850897687209852271715929) (12079531542465702405874535531384236506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05U ^ 2) = (q11EdgeS004G037082P05U * q11EdgeS004G037082P05U) := pow_two q11EdgeS004G037082P05U
  have hBridge8 : (q11EdgeS004G037082P05U ^ 2) = N3.frac (7999585158169268343850897687209852271715929) (12079531542465702405874535531384236506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt10 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1430516680170000000 : Int) * (1430516680170000000 : Int) * (1932725046794512384939925685021477841 : Int) = (2046377972244598071228900000000000000 : Int) * 1390224818795331529 * 1390224818795331529 := rfl
  have hBridge14 : (q11EdgeS004G037082Y * q11EdgeS004G037082Y) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G037082Y ^ 2) = (q11EdgeS004G037082Y * q11EdgeS004G037082Y) := pow_two q11EdgeS004G037082Y
  have hBridge16 : (q11EdgeS004G037082Y ^ 2) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := hBridge15.trans hBridge14
  have hInt17 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7999585158169268343850897687209852271715929 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 12079531542465702405874535531384236506250000) * (12079531542465702405874535531384236506250000 : Int) = (20789447484698006289031522687209852271715929 : Int) * 12079531542465702405874535531384236506250000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P05U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (20789447484698006289031522687209852271715929) (12079531542465702405874535531384236506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P05LogArgument = N3.frac (20789447484698006289031522687209852271715929) (12079531542465702405874535531384236506250000) := rfl
  have hInt23 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20789447484698006289031522687209852271715929 : Int) * 12079531542465702405874535531384236506250000 = (20789447484698006289031522687209852271715929 : Int) * 12079531542465702405874535531384236506250000 := rfl
  have hBridge26 : ((q11EdgeS004G037082P05U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P05AtanArgument_exact : q11EdgeS004G037082P05U / q11EdgeS004G037082Y = q11EdgeS004G037082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P05U = N3.frac (2828353789427565291173) (3475562046988328822500) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2828353789427565291173 : Int) * 1390224818795331529 * (3576291700425000000000 : Int) = (2828353789427565291173 : Int) * 3475562046988328822500 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P05U / q11EdgeS004G037082Y) = N3.frac (2828353789427565291173) (3576291700425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P05AtanArgument = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hInt10 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2828353789427565291173 : Int) * 3576291700425000000000 = (2828353789427565291173 : Int) * 3576291700425000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P05U / q11EdgeS004G037082Y) = q11EdgeS004G037082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P05LogK : Int := 1
def q11EdgeS004G037082P05LogDown : Rat := ((946155865569 : Rat) / 1099511627776)
def q11EdgeS004G037082P05LogUp : Rat := ((473077932785 : Rat) / 549755813888)
def q11EdgeS004G037082P05LogY : Rat := ((-153355762207 : Rat) / 2045667493345)
theorem q11EdgeS004G037082P05LogK_exact : logRed q11EdgeS004G037082P05LogArgument = q11EdgeS004G037082P05LogK := by
  have hBridge1 : q11EdgeS004G037082P05LogArgument = N3.frac (20789447484698006289031522687209852271715929) (12079531542465702405874535531384236506250000) := rfl
  have hInt2 : (12079531542465702405874535531384236506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3351907960223614230775501405585323249852169 : Int) * 20789447484698006289031522687209852271715929 + (-5768792793630630771433584877642340162737314 : Int) * 12079531542465702405874535531384236506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P05LogArgument.num = (20789447484698006289031522687209852271715929 : Int) ∧ q11EdgeS004G037082P05LogArgument.den = (12079531542465702405874535531384236506250000 : Nat) := N3.canonical hInt2 (3351907960223614230775501405585323249852169) (-5768792793630630771433584877642340162737314) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 20789447484698006289031522687209852271715929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (20789447484698006289031522687209852271715929 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 20789447484698006289031522687209852271715929 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 12079531542465702405874535531384236506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (12079531542465702405874535531384236506250000 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 12079531542465702405874535531384236506250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20789447484698006289031522687209852271715929 : Int) * 1 * (12079531542465702405874535531384236506250000 : Int) = (20789447484698006289031522687209852271715929 : Int) * 12079531542465702405874535531384236506250000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P05LogArgument / pow2z (0 : Int)) = N3.frac (20789447484698006289031522687209852271715929) (12079531542465702405874535531384236506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12079531542465702405874535531384236506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12079531542465702405874535531384236506249999 rfl
  have hInt41 : (4 : Int) * 12079531542465702405874535531384236506250000 < (20789447484698006289031522687209852271715929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14050216284231209243596425936092610790147786 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G037082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (143 : Int) - 143 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20789447484698006289031522687209852271715929 : Int) - (Nat.log2 12079531542465702405874535531384236506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G037082P05LogArgument (0) he hBridge42
theorem q11EdgeS004G037082P05LogDown_exact : rdn (q11EdgeS004G037082P05LogArgument / pow2z q11EdgeS004G037082P05LogK) = q11EdgeS004G037082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogArgument = N3.frac (20789447484698006289031522687209852271715929) (12079531542465702405874535531384236506250000) := rfl
  have hInt10 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24159063084931404811749071062768473012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20789447484698006289031522687209852271715929 : Int) * 1 * (24159063084931404811749071062768473012500000 : Int) = (20789447484698006289031522687209852271715929 : Int) * 12079531542465702405874535531384236506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P05LogArgument / pow2z q11EdgeS004G037082P05LogK) = N3.frac (20789447484698006289031522687209852271715929) (24159063084931404811749071062768473012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24159063084931404811749071062768473012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (946155865569 : Int) * 24159063084931404811749071062768473012500000 ≤ (20789447484698006289031522687209852271715929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4625065983360812164583054392518082845543904 rfl
  have hInt18 : (20789447484698006289031522687209852271715929 : Int) * 1099511627776 < ((946155865569 : Int)+1) * 24159063084931404811749071062768473012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19533997101570592647166016670250390166956095 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P05LogArgument / pow2z q11EdgeS004G037082P05LogK)) = N3.frac (946155865569) 1099511627776 := root129_rdn_cert (946155865569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P05LogDown = N3.frac (946155865569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (946155865569 : Int) * 1099511627776 = (946155865569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P05LogArgument / pow2z q11EdgeS004G037082P05LogK)) = q11EdgeS004G037082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P05LogUp_exact : rup (q11EdgeS004G037082P05LogArgument / pow2z q11EdgeS004G037082P05LogK) = q11EdgeS004G037082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogArgument = N3.frac (20789447484698006289031522687209852271715929) (12079531542465702405874535531384236506250000) := rfl
  have hInt10 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24159063084931404811749071062768473012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20789447484698006289031522687209852271715929 : Int) * 1 * (24159063084931404811749071062768473012500000 : Int) = (20789447484698006289031522687209852271715929 : Int) * 12079531542465702405874535531384236506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P05LogArgument / pow2z q11EdgeS004G037082P05LogK) = N3.frac (20789447484698006289031522687209852271715929) (24159063084931404811749071062768473012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24159063084931404811749071062768473012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((946155865570 : Int)-1) * 24159063084931404811749071062768473012500000 < (20789447484698006289031522687209852271715929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4625065983360812164583054392518082845543903 rfl
  have hInt18 : (20789447484698006289031522687209852271715929 : Int) * 1099511627776 ≤ (946155865570 : Int) * 24159063084931404811749071062768473012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19533997101570592647166016670250390166956096 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P05LogArgument / pow2z q11EdgeS004G037082P05LogK)) = N3.frac (946155865570) 1099511627776 := root129_rup_cert (946155865570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P05LogUp = N3.frac (473077932785) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (946155865570 : Int) * 549755813888 = (473077932785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P05LogArgument / pow2z q11EdgeS004G037082P05LogK)) = q11EdgeS004G037082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P05LogY_exact : logCoordinate q11EdgeS004G037082P05LogDown = q11EdgeS004G037082P05LogY := by
  have hBridge1 : q11EdgeS004G037082P05LogDown = N3.frac (946155865569) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((946155865569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-153355762207 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P05LogDown - (1 : Rat)) = N3.frac (-153355762207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((946155865569 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2045667493345 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P05LogDown + (1 : Rat)) = N3.frac (2045667493345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-153355762207 : Int) * 1099511627776 * (2045667493345 : Int) = (-153355762207 : Int) * 1099511627776 * (2045667493345 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P05LogDown - (1 : Rat)) / (q11EdgeS004G037082P05LogDown + (1 : Rat))) = N3.frac (-153355762207) (2045667493345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P05LogDown = ((q11EdgeS004G037082P05LogDown - (1 : Rat)) / (q11EdgeS004G037082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P05LogDown = N3.frac (-153355762207) (2045667493345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt23 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-153355762207 : Int) * 2045667493345 = (-153355762207 : Int) * 2045667493345 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P05LogDown = q11EdgeS004G037082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P05LogH0 : Rat := ((127292023440770214514372754278495162331648161744758978544838547740012302763062683606318404382528996947324799781080368855012516 : Rat) / 127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875)
def q11EdgeS004G037082P05LogH1 : Rat := ((10154583930072710644522406146373016888797279851372408147623336756387612014946531045259640723082707009 : Rat) / 30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875)
def q11EdgeS004G037082P05LogH2 : Rat := ((1456877200299442080884955582158814587549234457691430540111839150513892477216 : Rat) / 7255134348757712156737297151610038342990253064402321266739308298154947171875)
def q11EdgeS004G037082P05LogH3 : Rat := ((248759804606249088548227912834993614197708275134809 : Rat) / 1733705675355292767089413161506442737155002059611875)
def q11EdgeS004G037082P05LogH4 : Rat := ((46243972334831381177776916 : Rat) / 414290793839513146309613475)
def q11EdgeS004G037082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P05LogP1 : Rat := ((23517989802089929510849 : Rat) / 4184755493328415619289025)
def q11EdgeS004G037082P05LogP2 : Rat := ((553095844331205921842099348040717540408700801 : Rat) / 17512178538942351182721345065721643809646485450625)
def q11EdgeS004G037082P05LogP3 : Rat := ((13007702426559620018977821519589995915478911884931160256577524490049 : Rat) / 73284185340986991482194920723333720636265182468710315825649578769241890625)
def q11EdgeS004G037082P05LogP4 : Rat := ((305915013016449573867805309936135650747691057859580550879604556195289678592535424738041601 : Rat) / 306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625)
def q11EdgeS004G037082P05LogP5 : Rat := ((7194506156427069123952225753368093730084553492289257501533565518262475376004299965626686031299149537140142829249 : Rat) / 1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625)
def q11EdgeS004G037082P05LogP6 : Rat := ((169200322417925026833305124606772330107953882812772331286190540839526058066557479686713326671178727014270532924966127121694357500022401 : Rat) / 5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625)
theorem q11EdgeS004G037082P05LogH6_exact : hsum (q11EdgeS004G037082P05LogY ^ 2) 6 0 = q11EdgeS004G037082P05LogH6 := by
  have hBridge1 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt2 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge6 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge8 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P05LogH5_exact : hsum (q11EdgeS004G037082P05LogY ^ 2) 5 1 = q11EdgeS004G037082P05LogH5 := by
  have hBridge1 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt2 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge6 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge8 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23517989802089929510849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4184755493328415619289025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH6)) = q11EdgeS004G037082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 5 0 q11EdgeS004G037082P05LogH6 q11EdgeS004G037082P05LogH5 q11EdgeS004G037082P05LogH6_exact hBridge32
theorem q11EdgeS004G037082P05LogH4_exact : hsum (q11EdgeS004G037082P05LogY ^ 2) 4 2 = q11EdgeS004G037082P05LogH4 := by
  have hBridge1 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt2 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge6 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge8 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogH4 = N3.frac (46243972334831381177776916) (414290793839513146309613475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46032310426612571812179275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23517989802089929510849 : Int) * (1 : Int) * (46032310426612571812179275 : Int) = (23517989802089929510849 : Int) * 4184755493328415619289025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH5) = N3.frac (23517989802089929510849) (46032310426612571812179275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46032310426612571812179275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (414290793839513146309613475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46032310426612571812179275 + (23517989802089929510849 : Int) * 9) * (414290793839513146309613475 : Int) = (46243972334831381177776916 : Int) * 9 * 46032310426612571812179275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH5)) = N3.frac (46243972334831381177776916) (414290793839513146309613475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (414290793839513146309613475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (414290793839513146309613475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46243972334831381177776916 : Int) * 414290793839513146309613475 = (46243972334831381177776916 : Int) * 414290793839513146309613475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH5)) = q11EdgeS004G037082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 4 1 q11EdgeS004G037082P05LogH5 q11EdgeS004G037082P05LogH4 q11EdgeS004G037082P05LogH5_exact hBridge32
theorem q11EdgeS004G037082P05LogH3_exact : hsum (q11EdgeS004G037082P05LogY ^ 2) 3 3 = q11EdgeS004G037082P05LogH3 := by
  have hBridge1 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt2 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge6 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge8 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogH3 = N3.frac (248759804606249088548227912834993614197708275134809) (1733705675355292767089413161506442737155002059611875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P05LogH4 = N3.frac (46243972334831381177776916) (414290793839513146309613475) := rfl
  have hInt19 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (414290793839513146309613475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1733705675355292767089413161506442737155002059611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23517989802089929510849 : Int) * (46243972334831381177776916 : Int) * (1733705675355292767089413161506442737155002059611875 : Int) = (1087565269778693249740318334073223175565123761684 : Int) * 4184755493328415619289025 * 414290793839513146309613475 := rfl
  have hBridge23 : ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH4) = N3.frac (1087565269778693249740318334073223175565123761684) (1733705675355292767089413161506442737155002059611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1733705675355292767089413161506442737155002059611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1733705675355292767089413161506442737155002059611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1733705675355292767089413161506442737155002059611875 + (1087565269778693249740318334073223175565123761684 : Int) * 7) * (1733705675355292767089413161506442737155002059611875 : Int) = (248759804606249088548227912834993614197708275134809 : Int) * 7 * 1733705675355292767089413161506442737155002059611875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH4)) = N3.frac (248759804606249088548227912834993614197708275134809) (1733705675355292767089413161506442737155002059611875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1733705675355292767089413161506442737155002059611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1733705675355292767089413161506442737155002059611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (248759804606249088548227912834993614197708275134809 : Int) * 1733705675355292767089413161506442737155002059611875 = (248759804606249088548227912834993614197708275134809 : Int) * 1733705675355292767089413161506442737155002059611875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH4)) = q11EdgeS004G037082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 3 2 q11EdgeS004G037082P05LogH4 q11EdgeS004G037082P05LogH3 q11EdgeS004G037082P05LogH4_exact hBridge32
theorem q11EdgeS004G037082P05LogH2_exact : hsum (q11EdgeS004G037082P05LogY ^ 2) 2 4 = q11EdgeS004G037082P05LogH2 := by
  have hBridge1 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt2 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge6 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge8 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogH2 = N3.frac (1456877200299442080884955582158814587549234457691430540111839150513892477216) (7255134348757712156737297151610038342990253064402321266739308298154947171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P05LogH3 = N3.frac (248759804606249088548227912834993614197708275134809) (1733705675355292767089413161506442737155002059611875) := rfl
  have hInt19 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1733705675355292767089413161506442737155002059611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7255134348757712156737297151610038342990253064402321266739308298154947171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23517989802089929510849 : Int) * (248759804606249088548227912834993614197708275134809 : Int) * (7255134348757712156737297151610038342990253064402321266739308298154947171875 : Int) = (5850330547899649537496151836806918951183844810966286763977490882903042841 : Int) * 4184755493328415619289025 * 1733705675355292767089413161506442737155002059611875 := rfl
  have hBridge23 : ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH3) = N3.frac (5850330547899649537496151836806918951183844810966286763977490882903042841) (7255134348757712156737297151610038342990253064402321266739308298154947171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7255134348757712156737297151610038342990253064402321266739308298154947171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7255134348757712156737297151610038342990253064402321266739308298154947171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7255134348757712156737297151610038342990253064402321266739308298154947171875 + (5850330547899649537496151836806918951183844810966286763977490882903042841 : Int) * 5) * (7255134348757712156737297151610038342990253064402321266739308298154947171875 : Int) = (1456877200299442080884955582158814587549234457691430540111839150513892477216 : Int) * 5 * 7255134348757712156737297151610038342990253064402321266739308298154947171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH3)) = N3.frac (1456877200299442080884955582158814587549234457691430540111839150513892477216) (7255134348757712156737297151610038342990253064402321266739308298154947171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7255134348757712156737297151610038342990253064402321266739308298154947171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7255134348757712156737297151610038342990253064402321266739308298154947171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1456877200299442080884955582158814587549234457691430540111839150513892477216 : Int) * 7255134348757712156737297151610038342990253064402321266739308298154947171875 = (1456877200299442080884955582158814587549234457691430540111839150513892477216 : Int) * 7255134348757712156737297151610038342990253064402321266739308298154947171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH3)) = q11EdgeS004G037082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 2 3 q11EdgeS004G037082P05LogH3 q11EdgeS004G037082P05LogH2 q11EdgeS004G037082P05LogH3_exact hBridge32
theorem q11EdgeS004G037082P05LogH1_exact : hsum (q11EdgeS004G037082P05LogY ^ 2) 1 5 = q11EdgeS004G037082P05LogH1 := by
  have hBridge1 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt2 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge6 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge8 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogH1 = N3.frac (10154583930072710644522406146373016888797279851372408147623336756387612014946531045259640723082707009) (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P05LogH2 = N3.frac (1456877200299442080884955582158814587549234457691430540111839150513892477216) (7255134348757712156737297151610038342990253064402321266739308298154947171875) := rfl
  have hInt19 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7255134348757712156737297151610038342990253064402321266739308298154947171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23517989802089929510849 : Int) * (1456877200299442080884955582158814587549234457691430540111839150513892477216 : Int) * (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 : Int) = (34262823139539606458532033939095565362938366376186052245626191215501383907049887388687015757316384 : Int) * 4184755493328415619289025 * 7255134348757712156737297151610038342990253064402321266739308298154947171875 := rfl
  have hBridge23 : ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH2) = N3.frac (34262823139539606458532033939095565362938366376186052245626191215501383907049887388687015757316384) (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 + (34262823139539606458532033939095565362938366376186052245626191215501383907049887388687015757316384 : Int) * 3) * (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 : Int) = (10154583930072710644522406146373016888797279851372408147623336756387612014946531045259640723082707009 : Int) * 3 * 30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH2)) = N3.frac (10154583930072710644522406146373016888797279851372408147623336756387612014946531045259640723082707009) (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10154583930072710644522406146373016888797279851372408147623336756387612014946531045259640723082707009 : Int) * 30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 = (10154583930072710644522406146373016888797279851372408147623336756387612014946531045259640723082707009 : Int) * 30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH2)) = q11EdgeS004G037082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 1 4 q11EdgeS004G037082P05LogH2 q11EdgeS004G037082P05LogH1 q11EdgeS004G037082P05LogH2_exact hBridge32
theorem q11EdgeS004G037082P05LogH0_exact : hsum (q11EdgeS004G037082P05LogY ^ 2) 0 6 = q11EdgeS004G037082P05LogH0 := by
  have hBridge1 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt2 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge6 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge8 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P05LogH0 = N3.frac (127292023440770214514372754278495162331648161744758978544838547740012302763062683606318404382528996947324799781080368855012516) (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P05LogH1 = N3.frac (10154583930072710644522406146373016888797279851372408147623336756387612014946531045259640723082707009) (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875) := rfl
  have hInt19 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23517989802089929510849 : Int) * (10154583930072710644522406146373016888797279851372408147623336756387612014946531045259640723082707009 : Int) * (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 : Int) = (238815401311916286822081349800168145984672032094218325724943028459986566583044328922439967781432601610644230722690153840641 : Int) * 4184755493328415619289025 * 30360963320799513114191622337301763970303024454988666286133131695516331893118443473612861121976171875 := rfl
  have hBridge23 : ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH1) = N3.frac (238815401311916286822081349800168145984672032094218325724943028459986566583044328922439967781432601610644230722690153840641) (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 + (238815401311916286822081349800168145984672032094218325724943028459986566583044328922439967781432601610644230722690153840641 : Int) * 1) * (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 : Int) = (127292023440770214514372754278495162331648161744758978544838547740012302763062683606318404382528996947324799781080368855012516 : Int) * 1 * 127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH1)) = N3.frac (127292023440770214514372754278495162331648161744758978544838547740012302763062683606318404382528996947324799781080368855012516) (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127292023440770214514372754278495162331648161744758978544838547740012302763062683606318404382528996947324799781080368855012516 : Int) * 127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 = (127292023440770214514372754278495162331648161744758978544838547740012302763062683606318404382528996947324799781080368855012516 : Int) * 127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P05LogY ^ 2) * q11EdgeS004G037082P05LogH1)) = q11EdgeS004G037082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 0 5 q11EdgeS004G037082P05LogH1 q11EdgeS004G037082P05LogH0 q11EdgeS004G037082P05LogH1_exact hBridge32
theorem q11EdgeS004G037082P05LogP0_exact : (q11EdgeS004G037082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P05LogP0 := by
  have hBridge1 : q11EdgeS004G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P05LogP1_exact : (q11EdgeS004G037082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P05LogP1 := by
  have hBridge1 : q11EdgeS004G037082P05LogP1 = N3.frac (23517989802089929510849) (4184755493328415619289025) := rfl
  have hBridge2 : q11EdgeS004G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt4 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge8 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge10 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23517989802089929510849 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 1 * 4184755493328415619289025 := rfl
  have hBridge15 : (q11EdgeS004G037082P05LogP0 * (q11EdgeS004G037082P05LogY ^ 2)) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23517989802089929510849 : Int) * 4184755493328415619289025 = (23517989802089929510849 : Int) * 4184755493328415619289025 := rfl
  have hBridge19 : (q11EdgeS004G037082P05LogP0 * (q11EdgeS004G037082P05LogY ^ 2)) = q11EdgeS004G037082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 0 q11EdgeS004G037082P05LogP0 q11EdgeS004G037082P05LogP1 q11EdgeS004G037082P05LogP0_exact hBridge19
theorem q11EdgeS004G037082P05LogP2_exact : (q11EdgeS004G037082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P05LogP2 := by
  have hBridge1 : q11EdgeS004G037082P05LogP2 = N3.frac (553095844331205921842099348040717540408700801) (17512178538942351182721345065721643809646485450625) := rfl
  have hBridge2 : q11EdgeS004G037082P05LogP1 = N3.frac (23517989802089929510849) (4184755493328415619289025) := rfl
  have hBridge3 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt4 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge8 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge10 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge9.trans hBridge8
  have hInt11 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17512178538942351182721345065721643809646485450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23517989802089929510849 : Int) * (23517989802089929510849 : Int) * (17512178538942351182721345065721643809646485450625 : Int) = (553095844331205921842099348040717540408700801 : Int) * 4184755493328415619289025 * 4184755493328415619289025 := rfl
  have hBridge15 : (q11EdgeS004G037082P05LogP1 * (q11EdgeS004G037082P05LogY ^ 2)) = N3.frac (553095844331205921842099348040717540408700801) (17512178538942351182721345065721643809646485450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17512178538942351182721345065721643809646485450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17512178538942351182721345065721643809646485450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553095844331205921842099348040717540408700801 : Int) * 17512178538942351182721345065721643809646485450625 = (553095844331205921842099348040717540408700801 : Int) * 17512178538942351182721345065721643809646485450625 := rfl
  have hBridge19 : (q11EdgeS004G037082P05LogP1 * (q11EdgeS004G037082P05LogY ^ 2)) = q11EdgeS004G037082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 1 q11EdgeS004G037082P05LogP1 q11EdgeS004G037082P05LogP2 q11EdgeS004G037082P05LogP1_exact hBridge19
theorem q11EdgeS004G037082P05LogP3_exact : (q11EdgeS004G037082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P05LogP3 := by
  have hBridge1 : q11EdgeS004G037082P05LogP3 = N3.frac (13007702426559620018977821519589995915478911884931160256577524490049) (73284185340986991482194920723333720636265182468710315825649578769241890625) := rfl
  have hBridge2 : q11EdgeS004G037082P05LogP2 = N3.frac (553095844331205921842099348040717540408700801) (17512178538942351182721345065721643809646485450625) := rfl
  have hBridge3 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt4 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge8 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge10 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge9.trans hBridge8
  have hInt11 : (17512178538942351182721345065721643809646485450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (73284185340986991482194920723333720636265182468710315825649578769241890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553095844331205921842099348040717540408700801 : Int) * (23517989802089929510849 : Int) * (73284185340986991482194920723333720636265182468710315825649578769241890625 : Int) = (13007702426559620018977821519589995915478911884931160256577524490049 : Int) * 17512178538942351182721345065721643809646485450625 * 4184755493328415619289025 := rfl
  have hBridge15 : (q11EdgeS004G037082P05LogP2 * (q11EdgeS004G037082P05LogY ^ 2)) = N3.frac (13007702426559620018977821519589995915478911884931160256577524490049) (73284185340986991482194920723333720636265182468710315825649578769241890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73284185340986991482194920723333720636265182468710315825649578769241890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (73284185340986991482194920723333720636265182468710315825649578769241890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13007702426559620018977821519589995915478911884931160256577524490049 : Int) * 73284185340986991482194920723333720636265182468710315825649578769241890625 = (13007702426559620018977821519589995915478911884931160256577524490049 : Int) * 73284185340986991482194920723333720636265182468710315825649578769241890625 := rfl
  have hBridge19 : (q11EdgeS004G037082P05LogP2 * (q11EdgeS004G037082P05LogY ^ 2)) = q11EdgeS004G037082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 2 q11EdgeS004G037082P05LogP2 q11EdgeS004G037082P05LogP3 q11EdgeS004G037082P05LogP2_exact hBridge19
theorem q11EdgeS004G037082P05LogP4_exact : (q11EdgeS004G037082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P05LogP4 := by
  have hBridge1 : q11EdgeS004G037082P05LogP4 = N3.frac (305915013016449573867805309936135650747691057859580550879604556195289678592535424738041601) (306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625) := rfl
  have hBridge2 : q11EdgeS004G037082P05LogP3 = N3.frac (13007702426559620018977821519589995915478911884931160256577524490049) (73284185340986991482194920723333720636265182468710315825649578769241890625) := rfl
  have hBridge3 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt4 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge8 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge10 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge9.trans hBridge8
  have hInt11 : (73284185340986991482194920723333720636265182468710315825649578769241890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13007702426559620018977821519589995915478911884931160256577524490049 : Int) * (23517989802089929510849 : Int) * (306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625 : Int) = (305915013016449573867805309936135650747691057859580550879604556195289678592535424738041601 : Int) * 73284185340986991482194920723333720636265182468710315825649578769241890625 * 4184755493328415619289025 := rfl
  have hBridge15 : (q11EdgeS004G037082P05LogP3 * (q11EdgeS004G037082P05LogY ^ 2)) = N3.frac (305915013016449573867805309936135650747691057859580550879604556195289678592535424738041601) (306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305915013016449573867805309936135650747691057859580550879604556195289678592535424738041601 : Int) * 306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625 = (305915013016449573867805309936135650747691057859580550879604556195289678592535424738041601 : Int) * 306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625 := rfl
  have hBridge19 : (q11EdgeS004G037082P05LogP3 * (q11EdgeS004G037082P05LogY ^ 2)) = q11EdgeS004G037082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 3 q11EdgeS004G037082P05LogP3 q11EdgeS004G037082P05LogP4 q11EdgeS004G037082P05LogP3_exact hBridge19
theorem q11EdgeS004G037082P05LogP5_exact : (q11EdgeS004G037082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P05LogP5 := by
  have hBridge1 : q11EdgeS004G037082P05LogP5 = N3.frac (7194506156427069123952225753368093730084553492289257501533565518262475376004299965626686031299149537140142829249) (1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625) := rfl
  have hBridge2 : q11EdgeS004G037082P05LogP4 = N3.frac (305915013016449573867805309936135650747691057859580550879604556195289678592535424738041601) (306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625) := rfl
  have hBridge3 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt4 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge8 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge10 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge9.trans hBridge8
  have hInt11 : (306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305915013016449573867805309936135650747691057859580550879604556195289678592535424738041601 : Int) * (23517989802089929510849 : Int) * (1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625 : Int) = (7194506156427069123952225753368093730084553492289257501533565518262475376004299965626686031299149537140142829249 : Int) * 306676397179793061759511336740421858285889135908976427132657895914306382758772156299119809312890625 * 4184755493328415619289025 := rfl
  have hBridge15 : (q11EdgeS004G037082P05LogP4 * (q11EdgeS004G037082P05LogY ^ 2)) = N3.frac (7194506156427069123952225753368093730084553492289257501533565518262475376004299965626686031299149537140142829249) (1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7194506156427069123952225753368093730084553492289257501533565518262475376004299965626686031299149537140142829249 : Int) * 1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625 = (7194506156427069123952225753368093730084553492289257501533565518262475376004299965626686031299149537140142829249 : Int) * 1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625 := rfl
  have hBridge19 : (q11EdgeS004G037082P05LogP4 * (q11EdgeS004G037082P05LogY ^ 2)) = q11EdgeS004G037082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 4 q11EdgeS004G037082P05LogP4 q11EdgeS004G037082P05LogP5 q11EdgeS004G037082P05LogP4_exact hBridge19
theorem q11EdgeS004G037082P05LogP6_exact : (q11EdgeS004G037082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P05LogP6 := by
  have hBridge1 : q11EdgeS004G037082P05LogP6 = N3.frac (169200322417925026833305124606772330107953882812772331286190540839526058066557479686713326671178727014270532924966127121694357500022401) (5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625) := rfl
  have hBridge2 : q11EdgeS004G037082P05LogP5 = N3.frac (7194506156427069123952225753368093730084553492289257501533565518262475376004299965626686031299149537140142829249) (1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625) := rfl
  have hBridge3 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hInt4 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge8 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge10 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge9.trans hBridge8
  have hInt11 : (1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7194506156427069123952225753368093730084553492289257501533565518262475376004299965626686031299149537140142829249 : Int) * (23517989802089929510849 : Int) * (5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625 : Int) = (169200322417925026833305124606772330107953882812772331286190540839526058066557479686713326671178727014270532924966127121694357500022401 : Int) * 1283365737772306042702532049784797921067307976895603638576905098096488042388683225024201660755025902481961167175330087890625 * 4184755493328415619289025 := rfl
  have hBridge15 : (q11EdgeS004G037082P05LogP5 * (q11EdgeS004G037082P05LogY ^ 2)) = N3.frac (169200322417925026833305124606772330107953882812772331286190540839526058066557479686713326671178727014270532924966127121694357500022401) (5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169200322417925026833305124606772330107953882812772331286190540839526058066557479686713326671178727014270532924966127121694357500022401 : Int) * 5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625 = (169200322417925026833305124606772330107953882812772331286190540839526058066557479686713326671178727014270532924966127121694357500022401 : Int) * 5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625 := rfl
  have hBridge19 : (q11EdgeS004G037082P05LogP5 * (q11EdgeS004G037082P05LogY ^ 2)) = q11EdgeS004G037082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05LogY ^ 2) 5 q11EdgeS004G037082P05LogP5 q11EdgeS004G037082P05LogP6 q11EdgeS004G037082P05LogP5_exact hBridge19
def q11EdgeS004G037082P05LogPositive : QI := ⟨((596961271229 : Rat) / 1099511627776), ((596961271231 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082P05LogPositive_exact : logPos q11EdgeS004G037082P05LogArgument q11EdgeS004G037082P05LogK = q11EdgeS004G037082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P05LogArgument q11EdgeS004G037082P05LogK q11EdgeS004G037082P05LogDown q11EdgeS004G037082P05LogUp q11EdgeS004G037082P05LogY q11EdgeS004G037082P05LogH0 q11EdgeS004G037082P05LogP6 q11EdgeS004G037082P05LogPositive
    q11EdgeS004G037082P05LogDown_exact q11EdgeS004G037082P05LogUp_exact q11EdgeS004G037082P05LogY_exact q11EdgeS004G037082P05LogH0_exact q11EdgeS004G037082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P05LogDown = N3.frac (946155865569) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P05LogUp = N3.frac (473077932785) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P05LogY = N3.frac (-153355762207) (2045667493345) := rfl
  have hBridge7 : q11EdgeS004G037082P05LogH0 = N3.frac (127292023440770214514372754278495162331648161744758978544838547740012302763062683606318404382528996947324799781080368855012516) (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875) := rfl
  have hBridge8 : q11EdgeS004G037082P05LogP6 = N3.frac (169200322417925026833305124606772330107953882812772331286190540839526058066557479686713326671178727014270532924966127121694357500022401) (5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (946155865569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946155865568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2045667493345 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2045667493344 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-153355762207 : Int) * 1 < (0 : Int) * 2045667493345 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153355762206 rfl
  have hBridge16 : q11EdgeS004G037082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082P05LogY) = N3.frac (153355762207) (2045667493345) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-153355762207) (2045667493345))
  have hInt18 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-153355762207 : Int) * (127292023440770214514372754278495162331648161744758978544838547740012302763062683606318404382528996947324799781080368855012516 : Int) * (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 : Int) = (-19520965277630626965994528088892545968332099162917932142250475214424543961786729970165842425214783521136170900021246703685148263704782812 : Int) * 2045667493345 * 127053208039458298227550672928694994185663489712664760219113604711552316196479639277395964414747564345714155550357678701171875 := rfl
  have hBridge22 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0) = N3.frac (-19520965277630626965994528088892545968332099162917932142250475214424543961786729970165842425214783521136170900021246703685148263704782812) (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19520965277630626965994528088892545968332099162917932142250475214424543961786729970165842425214783521136170900021246703685148263704782812 : Int) * (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 : Int) = (-39041930555261253931989056177785091936664198325835864284500950428849087923573459940331684850429567042272341800042493407370296527409565624 : Int) * 1 * 259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) = N3.frac (-39041930555261253931989056177785091936664198325835864284500950428849087923573459940331684850429567042272341800042493407370296527409565624) (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10986404195082834796423682264768264976234529576093714955596575885043128259177058807429735302792547763257973945642895624302172782482734794538876727388316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153355762207 : Int) * (169200322417925026833305124606772330107953882812772331286190540839526058066557479686713326671178727014270532924966127121694357500022401 : Int) * (10986404195082834796423682264768264976234529576093714955596575885043128259177058807429735302792547763257973945642895624302172782482734794538876727388316650390625 : Int) = (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007 : Int) * 2045667493345 * 5370571821092132649021321912776715818070910030762878723117776367563120587930162805101498054176945820278979051874022153905163090639898792324462890625 := rfl
  have hBridge32 : ((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) = N3.frac (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007) (10986404195082834796423682264768264976234529576093714955596575885043128259177058807429735302792547763257973945642895624302172782482734794538876727388316650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2045667493345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-153355762207 : Int) * (-153355762207 : Int) * (4184755493328415619289025 : Int) = (23517989802089929510849 : Int) * 2045667493345 * 2045667493345 := rfl
  have hBridge37 : (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) = N3.frac (23517989802089929510849) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082P05LogY ^ 2) = (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogY) := pow_two q11EdgeS004G037082P05LogY
  have hBridge39 : (q11EdgeS004G037082P05LogY ^ 2) = N3.frac (23517989802089929510849) (4184755493328415619289025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4184755493328415619289025 - (23517989802089929510849 : Int) * 1) * (4184755493328415619289025 : Int) = (4161237503526325689778176 : Int) * 1 * 4184755493328415619289025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2)) = N3.frac (4161237503526325689778176) (4184755493328415619289025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10986404195082834796423682264768264976234529576093714955596575885043128259177058807429735302792547763257973945642895624302172782482734794538876727388316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4184755493328415619289025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10924661485805430698602267394728609652823204274295848699536336685092972605541521648263995464868989517292822258443514579255997534827784468883426823372800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4161237503526325689778176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007 : Int) * 4184755493328415619289025 * (10924661485805430698602267394728609652823204274295848699536336685092972605541521648263995464868989517292822258443514579255997534827784468883426823372800000000000 : Int) = (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007 : Int) * 10986404195082834796423682264768264976234529576093714955596575885043128259177058807429735302792547763257973945642895624302172782482734794538876727388316650390625 * (4161237503526325689778176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))) = N3.frac (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007) (10924661485805430698602267394728609652823204274295848699536336685092972605541521648263995464868989517292822258443514579255997534827784468883426823372800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10924661485805430698602267394728609652823204274295848699536336685092972605541521648263995464868989517292822258443514579255997534827784468883426823372800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007 : Int) * (5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000 : Int) = (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007 : Int) * 1 * 10924661485805430698602267394728609652823204274295848699536336685092972605541521648263995464868989517292822258443514579255997534827784468883426823372800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2)))) = N3.frac (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007) (5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G037082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G037082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((473077932785 : Int) * 1099511627776 - (946155865569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G037082P05LogUp - q11EdgeS004G037082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (946155865569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (946155865569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (946155865569 : Int) = (1 : Int) * 1099511627776 * (946155865569 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082P05LogUp - q11EdgeS004G037082P05LogDown) / q11EdgeS004G037082P05LogDown) = N3.frac (1) (946155865569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36051382903157921305387482402604411854316574105176300708469911060806809598287021439271185034067665407066313452863598111544791864931688747315308517130240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-39041930555261253931989056177785091936664198325835864284500950428849087923573459940331684850429567042272341800042493407370296527409565624 : Int) * 5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000 - (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007 : Int) * 259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875) * (36051382903157921305387482402604411854316574105176300708469911060806809598287021439271185034067665407066313452863598111544791864931688747315308517130240000000000 : Int) = (-5415424854554288417585393047378558079875850119119970714085374372879960486015854020546455663016295080633003865346383681317613265998770010442893125235210568547507 : Int) * 259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 * 5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) = N3.frac (-5415424854554288417585393047378558079875850119119970714085374372879960486015854020546455663016295080633003865346383681317613265998770010442893125235210568547507) (36051382903157921305387482402604411854316574105176300708469911060806809598287021439271185034067665407066313452863598111544791864931688747315308517130240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36051382903157921305387482402604411854316574105176300708469911060806809598287021439271185034067665407066313452863598111544791864931688747315308517130240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5415424854554288417585393047378558079875850119119970714085374372879960486015854020546455663016295080633003865346383681317613265998770010442893125235210568547507 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 36051382903157921305387482402604411854316574105176300708469911060806809598287021439271185034067665407066313452863598111544791864931688747315308517130240000000000) * (1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 : Int) = (955736794924640653541277596633107667749376172439384879844575204849058045576741573381706015214547241422453221190266426706748132232932436428734593331416237102587923910521 : Int) * 36051382903157921305387482402604411854316574105176300708469911060806809598287021439271185034067665407066313452863598111544791864931688747315308517130240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) + ((q11EdgeS004G037082P05LogK : Rat) * L2.lo)) = N3.frac (955736794924640653541277596633107667749376172439384879844575204849058045576741573381706015214547241422453221190266426706748132232932436428734593331416237102587923910521) (1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-39041930555261253931989056177785091936664198325835864284500950428849087923573459940331684850429567042272341800042493407370296527409565624 : Int) * 5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000 + (25947844410071041689402434917070681837822682291957857939154063043879080307435063033932841782363195740397438942808269564404293239707082324929199007 : Int) * 259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875) * (180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000 : Int) = (-27077124272769729530195900548141289838674723930598557273395602645775818261918374083431987600921235835607383355813052175617840984202599368860644958742607515603073 : Int) * 259908617611519458786813041509011438677835580536192114337749600708068408437481348193920409643335469906041171578583611506799164845263671875 * 5462330742902715349301133697364304826411602137147924349768168342546486302770760824131997732434494758646411129221757289627998767413892234441713411686400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) = N3.frac (-27077124272769729530195900548141289838674723930598557273395602645775818261918374083431987600921235835607383355813052175617840984202599368860644958742607515603073) (180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (946155865569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27077124272769729530195900548141289838674723930598557273395602645775818261918374083431987600921235835607383355813052175617840984202599368860644958742607515603073 : Int) * 946155865569 + (1 : Int) * 180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000) * (180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000 : Int) = (-27077124272579214498713866080581698269719418182389710203790376956098382147438892524806749780999678190731428349075432715392212601410360999640289482057807515603073 : Int) * 180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000 * 946155865569 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) + ((q11EdgeS004G037082P05LogUp - q11EdgeS004G037082P05LogDown) / q11EdgeS004G037082P05LogDown)) = N3.frac (-27077124272579214498713866080581698269719418182389710203790376956098382147438892524806749780999678190731428349075432715392212601410360999640289482057807515603073) (180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27077124272579214498713866080581698269719418182389710203790376956098382147438892524806749780999678190731428349075432715392212601410360999640289482057807515603073 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000) * (1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 : Int) = (955736794926517876093947089512276434704325096513829854706958776907918414582432268042150962305106150793839421413184630009787051137696177084319555279100844240000409677959 : Int) * 180256914515789606526937412013022059271582870525881503542349555304034047991435107196355925170338327035331567264317990557723959324658443736576542585651200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) + ((q11EdgeS004G037082P05LogUp - q11EdgeS004G037082P05LogDown) / q11EdgeS004G037082P05LogDown)) + ((q11EdgeS004G037082P05LogK : Rat) * L2.hi)) = N3.frac (955736794926517876093947089512276434704325096513829854706958776907918414582432268042150962305106150793839421413184630009787051137696177084319555279100844240000409677959) (1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (596961271229 : Int) * 1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 ≤ (955736794924640653541277596633107667749376172439384879844575204849058045576741573381706015214547241422453221190266426706748132232932436428734593331416237102587923910521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89340763887390766169422992619744234650579917777530298682115532686311418794925897035446878823565300458501998021029834852743615186190410347535648511214121017376082231296 rfl
  have hInt115 : (955736794924640653541277596633107667749376172439384879844575204849058045576741573381706015214547241422453221190266426706748132232932436428734593331416237102587923910521 : Int) * 1099511627776 < ((596961271229 : Int)+1) * 1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1670980666930867110070200171569924312923471552201781259348641843329646081121432571678966452918019924495907838544575541687529425093677204267469650176785878982623917768703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) + ((q11EdgeS004G037082P05LogK : Rat) * L2.lo))) = N3.frac (596961271229) 1099511627776 := root129_rdn_cert (596961271229 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((596961271231 : Int)-1) * 1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 < (955736794926517876093947089512276434704325096513829854706958776907918414582432268042150962305106150793839421413184630009787051137696177084319555279100844240000409677959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393047357652584899641091664884766055109356962480981646370314165613348212160582804295655271634082000148339936081045990768510183831253692298252097738684055919564039389183 rfl
  have hInt119 : (955736794926517876093947089512276434704325096513829854706958776907918414582432268042150962305106150793839421413184630009787051137696177084319555279100844240000409677959 : Int) * 1099511627776 ≤ (596961271231 : Int) * 1760321430818257876239623164189668547574051469979311558030757376015957499916358468714413331741585224954409836565605376540273040279867614615005298688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1367274073165672976598531499304902492464694507498329911660443210402609287755775664418758060107503224806069900484559385771762856448613922316753200949315944080435960610816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) + ((q11EdgeS004G037082P05LogUp - q11EdgeS004G037082P05LogDown) / q11EdgeS004G037082P05LogDown)) + ((q11EdgeS004G037082P05LogK : Rat) * L2.hi))) = N3.frac (596961271231) 1099511627776 := root129_rup_cert (596961271231 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082P05LogPositive.lo = N3.frac (596961271229) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G037082P05LogPositive.hi = N3.frac (596961271231) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (596961271229 : Int) * 1099511627776 = (596961271229 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) + ((q11EdgeS004G037082P05LogK : Rat) * L2.lo))) = q11EdgeS004G037082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (596961271231 : Int) * 1099511627776 = (596961271231 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082P05LogY * q11EdgeS004G037082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P05LogY) * q11EdgeS004G037082P05LogP6) / ((1 : Rat) - (q11EdgeS004G037082P05LogY ^ 2))))) + ((q11EdgeS004G037082P05LogUp - q11EdgeS004G037082P05LogDown) / q11EdgeS004G037082P05LogDown)) + ((q11EdgeS004G037082P05LogK : Rat) * L2.hi))) = q11EdgeS004G037082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082P05LogValue : QI := ⟨((596961271229 : Rat) / 1099511627776), ((596961271231 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082P05LogValue_exact : logI q11EdgeS004G037082P05LogArgument = q11EdgeS004G037082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P05LogArgument q11EdgeS004G037082P05LogK q11EdgeS004G037082P05LogPositive q11EdgeS004G037082P05LogValue q11EdgeS004G037082P05LogK_exact q11EdgeS004G037082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P05LogArgument = N3.frac (20789447484698006289031522687209852271715929) (12079531542465702405874535531384236506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12079531542465702405874535531384236506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12079531542465702405874535531384236506249999 rfl
  have hInt7 : (0 : Int) * 12079531542465702405874535531384236506250000 < (20789447484698006289031522687209852271715929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20789447484698006289031522687209852271715928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P05LogPositive.lo = N3.frac (596961271229) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082P05LogPositive.hi = N3.frac (596961271231) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G037082P05LogValue.lo = N3.frac (596961271229) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082P05LogValue.hi = N3.frac (596961271231) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (596961271229 : Int) * 1099511627776 = (596961271229 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082P05LogPositive.lo = q11EdgeS004G037082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (596961271231 : Int) * 1099511627776 = (596961271231 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G037082P05LogPositive.hi = q11EdgeS004G037082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P05AtanMagnitude : Rat := ((2828353789427565291173 : Rat) / 3576291700425000000000)
def q11EdgeS004G037082P05AtanReduced : Rat := ((2828353789427565291173 : Rat) / 3576291700425000000000)
def q11EdgeS004G037082P05AtanRatio : Rat := ((584540056435261164692 : Rat) / 22790228169982695873519)
def q11EdgeS004G037082P05AtanDown : Rat := ((3525132483 : Rat) / 137438953472)
def q11EdgeS004G037082P05AtanUp : Rat := ((28201059865 : Rat) / 1099511627776)
def q11EdgeS004G037082P05AtanIndex : Nat := 3
theorem q11EdgeS004G037082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P05AtanArgument = q11EdgeS004G037082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P05AtanArgument = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt5 : (0 : Int) * 3576291700425000000000 ≤ (2828353789427565291173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2828353789427565291173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P05AtanMagnitude = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hInt8 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2828353789427565291173 : Int) * 3576291700425000000000 = (2828353789427565291173 : Int) * 3576291700425000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P05AtanArgument = q11EdgeS004G037082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P05AtanMagnitude = q11EdgeS004G037082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P05AtanMagnitude = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (2828353789427565291173 : Int) * 1 ≤ (1 : Int) * 3576291700425000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747937910997434708827 rfl
  have hBridge6 : q11EdgeS004G037082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P05AtanReduced = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hInt8 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2828353789427565291173 : Int) * 3576291700425000000000 = (2828353789427565291173 : Int) * 3576291700425000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P05AtanMagnitude = q11EdgeS004G037082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P05AtanIndex_exact : atIdx q11EdgeS004G037082P05AtanReduced = q11EdgeS004G037082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P05AtanReduced = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt12 : (1 : Int) * 3576291700425000000000 ≤ (2828353789427565291173 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19050538614995522329384 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt24 : (3 : Int) * 3576291700425000000000 ≤ (2828353789427565291173 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11897955214145522329384 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt36 : (5 : Int) * 3576291700425000000000 ≤ (2828353789427565291173 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4745371813295522329384 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G037082P05AtanIndex]
theorem q11EdgeS004G037082P05AtanRatio_exact : (q11EdgeS004G037082P05AtanReduced - (q11EdgeS004G037082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P05AtanReduced * ((q11EdgeS004G037082P05AtanIndex : Rat) / 4)) = q11EdgeS004G037082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P05AtanReduced = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G037082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G037082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2828353789427565291173 : Int) * 4 - (3 : Int) * 3576291700425000000000) * (3576291700425000000000 : Int) = (146135014108815291173 : Int) * 3576291700425000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082P05AtanReduced - ((q11EdgeS004G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (146135014108815291173) (3576291700425000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4768388933900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2828353789427565291173 : Int) * (3 : Int) * (4768388933900000000000 : Int) = (2828353789427565291173 : Int) * 3576291700425000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082P05AtanReduced * ((q11EdgeS004G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2828353789427565291173) (4768388933900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4768388933900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4768388933900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4768388933900000000000 + (2828353789427565291173 : Int) * 1) * (4768388933900000000000 : Int) = (7596742723327565291173 : Int) * 1 * 4768388933900000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P05AtanReduced * ((q11EdgeS004G037082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7596742723327565291173) (4768388933900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4768388933900000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22790228169982695873519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7596742723327565291173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (146135014108815291173 : Int) * 4768388933900000000000 * (22790228169982695873519 : Int) = (584540056435261164692 : Int) * 3576291700425000000000 * (7596742723327565291173 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P05AtanReduced - ((q11EdgeS004G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P05AtanReduced * ((q11EdgeS004G037082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (584540056435261164692) (22790228169982695873519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P05AtanRatio = N3.frac (584540056435261164692) (22790228169982695873519) := rfl
  have hInt35 : (22790228169982695873519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22790228169982695873519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (584540056435261164692 : Int) * 22790228169982695873519 = (584540056435261164692 : Int) * 22790228169982695873519 := rfl
  have hBridge38 : ((q11EdgeS004G037082P05AtanReduced - ((q11EdgeS004G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P05AtanReduced * ((q11EdgeS004G037082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P05AtanDown_exact : rdn q11EdgeS004G037082P05AtanRatio = q11EdgeS004G037082P05AtanDown := by
  have hBridge1 : q11EdgeS004G037082P05AtanRatio = N3.frac (584540056435261164692) (22790228169982695873519) := rfl
  have hInt2 : 0 < (22790228169982695873519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28201059864 : Int) * 22790228169982695873519 ≤ (584540056435261164692 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15507732980963446343576 rfl
  have hInt4 : (584540056435261164692 : Int) * 1099511627776 < ((28201059864 : Int)+1) * 22790228169982695873519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7282495189019249529942 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P05AtanRatio) = N3.frac (28201059864) 1099511627776 := root129_rdn_cert (28201059864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28201059864 : Int) * 137438953472 = (3525132483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P05AtanRatio) = q11EdgeS004G037082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P05AtanUp_exact : rup q11EdgeS004G037082P05AtanRatio = q11EdgeS004G037082P05AtanUp := by
  have hBridge1 : q11EdgeS004G037082P05AtanRatio = N3.frac (584540056435261164692) (22790228169982695873519) := rfl
  have hInt2 : 0 < (22790228169982695873519 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28201059865 : Int)-1) * 22790228169982695873519 < (584540056435261164692 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15507732980963446343575 rfl
  have hInt4 : (584540056435261164692 : Int) * 1099511627776 ≤ (28201059865 : Int) * 22790228169982695873519 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7282495189019249529943 rfl
  have hBridge5 : (rup q11EdgeS004G037082P05AtanRatio) = N3.frac (28201059865) 1099511627776 := root129_rup_cert (28201059865 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P05AtanUp = N3.frac (28201059865) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28201059865 : Int) * 1099511627776 = (28201059865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P05AtanRatio) = q11EdgeS004G037082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P05AtanH0 : Rat := ((925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053 : Rat) / (385 * 2 ^ 370))
def q11EdgeS004G037082P05AtanH1 : Rat := ((48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS004G037082P05AtanH2 : Rat := ((518735231110678539484424674516066275025001441459706572870587545701333 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G037082P05AtanH3 : Rat := ((3922923981224254564212855409664666639664666935 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G037082P05AtanH4 : Rat := ((207672286215060073695023 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G037082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P05AtanP1 : Rat := ((12426559022701745289 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G037082P05AtanP2 : Rat := ((154419369144690154988830341166633693521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G037082P05AtanP3 : Rat := ((1918901404924860933698666260879661469126513454879031572569 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G037082P05AtanP4 : Rat := ((23845341567044085888710007612704343279635397664005769468686629138450557377441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G037082P05AtanP5 : Rat := ((296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G037082P05AtanP6 : Rat := ((3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G037082P05AtanH6_exact : hsum (-q11EdgeS004G037082P05AtanDown ^ 2) 6 0 = q11EdgeS004G037082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge8 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (-12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P05AtanH5_exact : hsum (-q11EdgeS004G037082P05AtanDown ^ 2) 5 1 = q11EdgeS004G037082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge8 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (-12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12426559022701745289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH6)) = q11EdgeS004G037082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P05AtanDown ^ 2) 5 0 q11EdgeS004G037082P05AtanH6 q11EdgeS004G037082P05AtanH5 q11EdgeS004G037082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f70eec4316b02f58 : q11EdgeS004G037082P05AtanH4 = N3.frac (207672286215060073695023) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanH4_exact : hsum (-q11EdgeS004G037082P05AtanDown ^ 2) 4 2 = q11EdgeS004G037082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge8 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (-12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P05AtanH4 = N3.frac (207672286215060073695023) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f70eec4316b02f58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12426559022701745289 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-12426559022701745289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH5) = N3.frac (-12426559022701745289) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-12426559022701745289 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207672286215060073695023 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH5)) = N3.frac (207672286215060073695023) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207672286215060073695023 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207672286215060073695023 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH5)) = q11EdgeS004G037082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P05AtanDown ^ 2) 4 1 q11EdgeS004G037082P05AtanH5 q11EdgeS004G037082P05AtanH4 q11EdgeS004G037082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a10dc28a2c68e0d3 : q11EdgeS004G037082P05AtanH3 = N3.frac (3922923981224254564212855409664666639664666935) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanH3_exact : hsum (-q11EdgeS004G037082P05AtanDown ^ 2) 3 3 = q11EdgeS004G037082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge8 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (-12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P05AtanH3 = N3.frac (3922923981224254564212855409664666639664666935) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a10dc28a2c68e0d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P05AtanH4 = N3.frac (207672286215060073695023) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f70eec4316b02f58
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12426559022701745289 : Int) * (207672286215060073695023 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-286739102447872671061572331634997912555183 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH4) = N3.frac (-286739102447872671061572331634997912555183) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-286739102447872671061572331634997912555183 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3922923981224254564212855409664666639664666935 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH4)) = N3.frac (3922923981224254564212855409664666639664666935) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3922923981224254564212855409664666639664666935 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3922923981224254564212855409664666639664666935 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH4)) = q11EdgeS004G037082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P05AtanDown ^ 2) 3 2 q11EdgeS004G037082P05AtanH4 q11EdgeS004G037082P05AtanH3 q11EdgeS004G037082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5de492d2c878c6f5 : q11EdgeS004G037082P05AtanH2 = N3.frac (518735231110678539484424674516066275025001441459706572870587545701333) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanH2_exact : hsum (-q11EdgeS004G037082P05AtanDown ^ 2) 2 4 = q11EdgeS004G037082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge8 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (-12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P05AtanH2 = N3.frac (518735231110678539484424674516066275025001441459706572870587545701333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5de492d2c878c6f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P05AtanH3 = N3.frac (3922923981224254564212855409664666639664666935) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a10dc28a2c68e0d3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12426559022701745289 : Int) * (3922923981224254564212855409664666639664666935 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-48748446394255312583073181812323088502717734839889478131390319215 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH3) = N3.frac (-48748446394255312583073181812323088502717734839889478131390319215) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-48748446394255312583073181812323088502717734839889478131390319215 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518735231110678539484424674516066275025001441459706572870587545701333 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH3)) = N3.frac (518735231110678539484424674516066275025001441459706572870587545701333) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518735231110678539484424674516066275025001441459706572870587545701333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518735231110678539484424674516066275025001441459706572870587545701333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH3)) = q11EdgeS004G037082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P05AtanDown ^ 2) 2 3 q11EdgeS004G037082P05AtanH3 q11EdgeS004G037082P05AtanH2 q11EdgeS004G037082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd05978da6f0db82 : q11EdgeS004G037082P05AtanH1 = N3.frac (48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanH1_exact : hsum (-q11EdgeS004G037082P05AtanDown ^ 2) 1 5 = q11EdgeS004G037082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge8 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (-12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P05AtanH1 = N3.frac (48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fd05978da6f0db82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P05AtanH2 = N3.frac (518735231110678539484424674516066275025001441459706572870587545701333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5de492d2c878c6f5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12426559022701745289 : Int) * (518735231110678539484424674516066275025001441459706572870587545701333 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-6446093966551677490042205570263632358078872801244694681340258475310006925434308633770237 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH2) = N3.frac (-6446093966551677490042205570263632358078872801244694681340258475310006925434308633770237) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-6446093966551677490042205570263632358078872801244694681340258475310006925434308633770237 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH2)) = N3.frac (48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH2)) = q11EdgeS004G037082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P05AtanDown ^ 2) 1 4 q11EdgeS004G037082P05AtanH2 q11EdgeS004G037082P05AtanH1 q11EdgeS004G037082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb610ad8657a2740 : q11EdgeS004G037082P05AtanH0 = N3.frac (925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanH0_exact : hsum (-q11EdgeS004G037082P05AtanDown ^ 2) 0 6 = q11EdgeS004G037082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge8 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (-12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P05AtanH0 = N3.frac (925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fb610ad8657a2740
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P05AtanH1 = N3.frac (48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fd05978da6f0db82
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12426559022701745289 : Int) * (48996839898648916418364347760639871103226721604182856946888108787163870004778986566636688649 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-202954040975476186501304508903222273625768613278065792838579215210229440050611082694172669612255840703998508187 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH1) = N3.frac (-202954040975476186501304508903222273625768613278065792838579215210229440050611082694172669612255840703998508187) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-202954040975476186501304508903222273625768613278065792838579215210229440050611082694172669612255840703998508187 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH1)) = N3.frac (925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P05AtanDown ^ 2)) * q11EdgeS004G037082P05AtanH1)) = q11EdgeS004G037082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P05AtanDown ^ 2) 0 5 q11EdgeS004G037082P05AtanH1 q11EdgeS004G037082P05AtanH0 q11EdgeS004G037082P05AtanH1_exact hBridge33
theorem q11EdgeS004G037082P05AtanP0_exact : (q11EdgeS004G037082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e1717820b3cf583 : q11EdgeS004G037082P05AtanP1 = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanP1_exact : (q11EdgeS004G037082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P05AtanP1 = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e1717820b3cf583
  have hBridge2 : q11EdgeS004G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge10 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12426559022701745289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P05AtanP0 * (q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12426559022701745289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (12426559022701745289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P05AtanP0 * (q11EdgeS004G037082P05AtanDown ^ 2)) = q11EdgeS004G037082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05AtanDown ^ 2) 0 q11EdgeS004G037082P05AtanP0 q11EdgeS004G037082P05AtanP1 q11EdgeS004G037082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd94c8bb21662f16 : q11EdgeS004G037082P05AtanP2 = N3.frac (154419369144690154988830341166633693521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanP2_exact : (q11EdgeS004G037082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P05AtanP2 = N3.frac (154419369144690154988830341166633693521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bd94c8bb21662f16
  have hBridge2 : q11EdgeS004G037082P05AtanP1 = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0e1717820b3cf583
  have hBridge3 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge10 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12426559022701745289 : Int) * (12426559022701745289 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (154419369144690154988830341166633693521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P05AtanP1 * (q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (154419369144690154988830341166633693521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154419369144690154988830341166633693521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (154419369144690154988830341166633693521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P05AtanP1 * (q11EdgeS004G037082P05AtanDown ^ 2)) = q11EdgeS004G037082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05AtanDown ^ 2) 1 q11EdgeS004G037082P05AtanP1 q11EdgeS004G037082P05AtanP2 q11EdgeS004G037082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5d0f0d6254bcfd99 : q11EdgeS004G037082P05AtanP3 = N3.frac (1918901404924860933698666260879661469126513454879031572569) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanP3_exact : (q11EdgeS004G037082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P05AtanP3 = N3.frac (1918901404924860933698666260879661469126513454879031572569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5d0f0d6254bcfd99
  have hBridge2 : q11EdgeS004G037082P05AtanP2 = N3.frac (154419369144690154988830341166633693521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_bd94c8bb21662f16
  have hBridge3 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge10 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154419369144690154988830341166633693521 : Int) * (12426559022701745289 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1918901404924860933698666260879661469126513454879031572569 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P05AtanP2 * (q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (1918901404924860933698666260879661469126513454879031572569) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1918901404924860933698666260879661469126513454879031572569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1918901404924860933698666260879661469126513454879031572569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P05AtanP2 * (q11EdgeS004G037082P05AtanDown ^ 2)) = q11EdgeS004G037082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05AtanDown ^ 2) 2 q11EdgeS004G037082P05AtanP2 q11EdgeS004G037082P05AtanP3 q11EdgeS004G037082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f33bd3986fd0a6ab : q11EdgeS004G037082P05AtanP4 = N3.frac (23845341567044085888710007612704343279635397664005769468686629138450557377441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanP4_exact : (q11EdgeS004G037082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P05AtanP4 = N3.frac (23845341567044085888710007612704343279635397664005769468686629138450557377441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f33bd3986fd0a6ab
  have hBridge2 : q11EdgeS004G037082P05AtanP3 = N3.frac (1918901404924860933698666260879661469126513454879031572569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5d0f0d6254bcfd99
  have hBridge3 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge10 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1918901404924860933698666260879661469126513454879031572569 : Int) * (12426559022701745289 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (23845341567044085888710007612704343279635397664005769468686629138450557377441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P05AtanP3 * (q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (23845341567044085888710007612704343279635397664005769468686629138450557377441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23845341567044085888710007612704343279635397664005769468686629138450557377441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (23845341567044085888710007612704343279635397664005769468686629138450557377441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P05AtanP3 * (q11EdgeS004G037082P05AtanDown ^ 2)) = q11EdgeS004G037082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05AtanDown ^ 2) 3 q11EdgeS004G037082P05AtanP3 q11EdgeS004G037082P05AtanP4 q11EdgeS004G037082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64d012b6cf869f4e : q11EdgeS004G037082P05AtanP5 = N3.frac (296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanP5_exact : (q11EdgeS004G037082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P05AtanP5 = N3.frac (296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_64d012b6cf869f4e
  have hBridge2 : q11EdgeS004G037082P05AtanP4 = N3.frac (23845341567044085888710007612704343279635397664005769468686629138450557377441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f33bd3986fd0a6ab
  have hBridge3 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge10 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23845341567044085888710007612704343279635397664005769468686629138450557377441 : Int) * (12426559022701745289 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P05AtanP4 * (q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P05AtanP4 * (q11EdgeS004G037082P05AtanDown ^ 2)) = q11EdgeS004G037082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05AtanDown ^ 2) 4 q11EdgeS004G037082P05AtanP4 q11EdgeS004G037082P05AtanP5 q11EdgeS004G037082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_202f002ac0997af8 : q11EdgeS004G037082P05AtanP6 = N3.frac (3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanP6_exact : (q11EdgeS004G037082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P05AtanP6 = N3.frac (3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_202f002ac0997af8
  have hBridge2 : q11EdgeS004G037082P05AtanP5 = N3.frac (296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_64d012b6cf869f4e
  have hBridge3 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3525132483 : Int) * (3525132483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12426559022701745289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P05AtanDown ^ 2) = (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanDown) := pow_two q11EdgeS004G037082P05AtanDown
  have hBridge10 : (q11EdgeS004G037082P05AtanDown ^ 2) = N3.frac (12426559022701745289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296315544399356659481361297969053464929507729158531569199517631404651735894765925221745416625449 : Int) * (12426559022701745289 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P05AtanP5 * (q11EdgeS004G037082P05AtanDown ^ 2)) = N3.frac (3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P05AtanP5 * (q11EdgeS004G037082P05AtanDown ^ 2)) = q11EdgeS004G037082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P05AtanDown ^ 2) 5 q11EdgeS004G037082P05AtanP5 q11EdgeS004G037082P05AtanP6 q11EdgeS004G037082P05AtanP5_exact hBridge19
def q11EdgeS004G037082P05AtanSeries : QI := ⟨((801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253 : Rat) / (5005 * 2 ^ 481)), ((801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS004G037082P05AtanShifted : QI := ⟨((1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Rat) / (477313995361328125 * 2 ^ 481)), ((1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G037082P05AtanPositive : QI := ⟨((1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Rat) / (477313995361328125 * 2 ^ 481)), ((1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G037082P05AtanValue : QI := ⟨((11495809841 : Rat) / 17179869184), ((367865914913 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9771ecbbcebaea90 : q11EdgeS004G037082P05AtanSeries.lo = N3.frac (801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5ee90b2ee5af9fc : q11EdgeS004G037082P05AtanSeries.hi = N3.frac (801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanSeries_exact : atser q11EdgeS004G037082P05AtanRatio = q11EdgeS004G037082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P05AtanRatio q11EdgeS004G037082P05AtanDown q11EdgeS004G037082P05AtanUp q11EdgeS004G037082P05AtanH0 q11EdgeS004G037082P05AtanP6 q11EdgeS004G037082P05AtanSeries
    q11EdgeS004G037082P05AtanDown_exact q11EdgeS004G037082P05AtanUp_exact q11EdgeS004G037082P05AtanH0_exact q11EdgeS004G037082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P05AtanDown = N3.frac (3525132483) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G037082P05AtanUp = N3.frac (28201059865) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082P05AtanH0 = N3.frac (925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fb610ad8657a2740
  have hBridge7 : q11EdgeS004G037082P05AtanP6 = N3.frac (3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_202f002ac0997af8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3525132483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3525132483 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3525132483 : Int) * (925686473791780535576647525969325007398963319468337960034803813401647856621132621668434520453598957642606046430053 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (3263167457837133744368377330036053645166300937983344432940642733154419585102481228894348183809509579840891679042786017711599 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanH0) = N3.frac (3263167457837133744368377330036053645166300937983344432940642733154419585102481228894348183809509579840891679042786017711599) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3525132483 : Int) * (3682182601822605105213610948540794085576843402597091705534170603423084560361717558992282045336208192225129113259761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (12980181498022320260070132608425594681681212471099254532508375660590426375786864796875162184312346154463510686020969517916563 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanP6) = N3.frac (12980181498022320260070132608425594681681212471099254532508375660590426375786864796875162184312346154463510686020969517916563) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12980181498022320260070132608425594681681212471099254532508375660590426375786864796875162184312346154463510686020969517916563 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (12980181498022320260070132608425594681681212471099254532508375660590426375786864796875162184312346154463510686020969517916563 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanP6) / (13 : Rat)) = N3.frac (12980181498022320260070132608425594681681212471099254532508375660590426375786864796875162184312346154463510686020969517916563) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3263167457837133744368377330036053645166300937983344432940642733154419585102481228894348183809509579840891679042786017711599 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (12980181498022320260070132608425594681681212471099254532508375660590426375786864796875162184312346154463510686020969517916563 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanH0) - ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanP6) / (13 : Rat))) = N3.frac (801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3263167457837133744368377330036053645166300937983344432940642733154419585102481228894348183809509579840891679042786017711599 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (12980181498022320260070132608425594681681212471099254532508375660590426375786864796875162184312346154463510686020969517916563 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (801313376805813381673752777553905243011110787223073299927076321866827608245934092589470320053383318845134308050106642765141449883003635633546591763 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanH0) + ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanP6) / (13 : Rat))) = N3.frac (801313376805813381673752777553905243011110787223073299927076321866827608245934092589470320053383318845134308050106642765141449883003635633546591763) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28201059865 : Int) * 137438953472 - (3525132483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G037082P05AtanUp - q11EdgeS004G037082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((801313376805813381673752777553905243011110787223073299927076321866827608245934092589470320053383318845134308050106642765141449883003635633546591763 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanH0) + ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P05AtanUp - q11EdgeS004G037082P05AtanDown)) = N3.frac (801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082P05AtanSeries.lo = N3.frac (801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9771ecbbcebaea90
  have hBridge52 : q11EdgeS004G037082P05AtanSeries.hi = N3.frac (801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d5ee90b2ee5af9fc
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanH0) - ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanP6) / (13 : Rat))) = q11EdgeS004G037082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanH0) + ((q11EdgeS004G037082P05AtanDown * q11EdgeS004G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P05AtanUp - q11EdgeS004G037082P05AtanDown)) = q11EdgeS004G037082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cf12f6047777c650 : q11EdgeS004G037082P05AtanShifted.lo = N3.frac (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b41472a3f9939ede : q11EdgeS004G037082P05AtanShifted.hi = N3.frac (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanShifted_exact : atanS q11EdgeS004G037082P05AtanReduced = q11EdgeS004G037082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P05AtanReduced q11EdgeS004G037082P05AtanRatio q11EdgeS004G037082P05AtanIndex q11EdgeS004G037082P05AtanSeries q11EdgeS004G037082P05AtanShifted
    q11EdgeS004G037082P05AtanIndex_exact q11EdgeS004G037082P05AtanRatio_exact q11EdgeS004G037082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P05AtanSeries.lo = N3.frac (801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9771ecbbcebaea90
  have hBridge9 : q11EdgeS004G037082P05AtanSeries.hi = N3.frac (801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d5ee90b2ee5af9fc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (801313376805813381663758037800428056410856785114585592022181788264081182255902643330815691744027432951540433168186136226204546654767489104750838253 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G037082P05AtanSeries.lo) = N3.frac (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (801313376834233911479217718860150287217981589523385604694576531958303064862333308503591856039692586101559203719103646051386467231107859705040469523 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G037082P05AtanSeries.hi) = N3.frac (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P05AtanShifted.lo = N3.frac (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf12f6047777c650
  have hBridge21 : q11EdgeS004G037082P05AtanShifted.hi = N3.frac (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b41472a3f9939ede
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G037082P05AtanSeries.lo) = q11EdgeS004G037082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G037082P05AtanSeries.hi) = q11EdgeS004G037082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f16cc05add4592dc : q11EdgeS004G037082P05AtanPositive.lo = N3.frac (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a198a0c1fe588356 : q11EdgeS004G037082P05AtanPositive.hi = N3.frac (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P05AtanPositive_exact : atanP q11EdgeS004G037082P05AtanMagnitude = q11EdgeS004G037082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P05AtanMagnitude q11EdgeS004G037082P05AtanReduced q11EdgeS004G037082P05AtanShifted q11EdgeS004G037082P05AtanPositive
    q11EdgeS004G037082P05AtanReduced_exact q11EdgeS004G037082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P05AtanMagnitude = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hInt5 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (2828353789427565291173 : Int) * 1 ≤ (1 : Int) * 3576291700425000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747937910997434708827 rfl
  have hBridge8 : q11EdgeS004G037082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P05AtanShifted.lo = N3.frac (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf12f6047777c650
  have hBridge10 : q11EdgeS004G037082P05AtanShifted.hi = N3.frac (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b41472a3f9939ede
  have hBridge11 : q11EdgeS004G037082P05AtanPositive.lo = N3.frac (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f16cc05add4592dc
  have hBridge12 : q11EdgeS004G037082P05AtanPositive.hi = N3.frac (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a198a0c1fe588356
  have hInt13 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G037082P05AtanShifted.lo = q11EdgeS004G037082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G037082P05AtanShifted.hi = q11EdgeS004G037082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G037082P05AtanValue_exact : atanI q11EdgeS004G037082P05AtanArgument = q11EdgeS004G037082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P05AtanArgument q11EdgeS004G037082P05AtanMagnitude q11EdgeS004G037082P05AtanPositive q11EdgeS004G037082P05AtanValue
    q11EdgeS004G037082P05AtanMagnitude_exact q11EdgeS004G037082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P05AtanArgument = N3.frac (2828353789427565291173) (3576291700425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt7 : (0 : Int) * 3576291700425000000000 ≤ (2828353789427565291173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2828353789427565291173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P05AtanPositive.lo = N3.frac (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f16cc05add4592dc
  have hBridge10 : q11EdgeS004G037082P05AtanPositive.hi = N3.frac (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a198a0c1fe588356
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (735731829824 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2125925523483287943566334260830209652264777690584476494216087455982297136532700733512527908070058368358139385115639656950951898409988115392295818922079089225367552 rfl
  have hInt13 : (1994122352443936007311612355323991177664442514802256897045859897837230516237359270221769877709575022793860315049492141900646960939729891267508699928516325434358877 : Int) * 1099511627776 < ((735731829824 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 854183022646232685947386086596166187020449837804153535471809383717445286103889638325494714197240771743280786672125874129621587589088321214680181077920910774632447 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P05AtanPositive.lo) = N3.frac (735731829824) 1099511627776 := root129_rdn_cert (735731829824 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((735731829826 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2125925527807976365244581714368206590280165122361604229008538948147393489781234217124722878184320825594837152880907451707734087748068192444903097368460945342332927 rfl
  have hInt17 : (1994122352446646400248958659649894623198505338353342331710866364807893419434316937223363098935432853509747674157709673529874769716286445193544873320483114273309603 : Int) * 1099511627776 ≤ (735731829826 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 854183018321544264269138633058169249005062406027025800679357891552348932855356154713299744082978314506583018906858079372839398251008244162072902631539054657667072 rfl
  have hBridge18 : (rup q11EdgeS004G037082P05AtanPositive.hi) = N3.frac (735731829826) 1099511627776 := root129_rup_cert (735731829826 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P05AtanValue.lo = N3.frac (11495809841) (17179869184) := rfl
  have hBridge20 : q11EdgeS004G037082P05AtanValue.hi = N3.frac (367865914913) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735731829824 : Int) * 17179869184 = (11495809841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P05AtanPositive.lo) = q11EdgeS004G037082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (735731829826 : Int) * 549755813888 = (367865914913 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P05AtanPositive.hi) = q11EdgeS004G037082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P05 : EV := ⟨⟨((105189488683 : Rat) / 1099511627776), ((52594744343 : Rat) / 549755813888)⟩, ⟨((596961271229 : Rat) / 2199023255552), ((596961271231 : Rat) / 2199023255552)⟩, ⟨((11495809841 : Rat) / 17179869184), ((367865914913 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G037082P05AtU_exact : edge q11EdgeS004G037082P05U q11EdgeS004G037082Y = q11EdgeS004G037082P05 := by
  refine q11Edge082_exact q11EdgeS004G037082P05U q11EdgeS004G037082Y q11EdgeS004G037082P05LogArgument q11EdgeS004G037082P05AtanArgument q11EdgeS004G037082P05LogValue q11EdgeS004G037082P05AtanValue q11EdgeS004G037082P05
    q11EdgeS004G037082P05LogArgument_exact q11EdgeS004G037082P05AtanArgument_exact q11EdgeS004G037082P05LogValue_exact q11EdgeS004G037082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P05U = N3.frac (2828353789427565291173) (3475562046988328822500) := rfl
  have hBridge5 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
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
  have hInt17 : 0 < (3475562046988328822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3475562046988328822499 rfl
  have hInt18 : (0 : Int) * 3475562046988328822500 ≤ (2828353789427565291173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2828353789427565291173 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P05LogValue.lo = N3.frac (596961271229) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082P05LogValue.hi = N3.frac (596961271231) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (596961271229 : Int) * (2199023255552 : Int) = (596961271229 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.lo) = N3.frac (596961271229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (596961271231 : Int) * (2199023255552 : Int) = (596961271231 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.hi) = N3.frac (596961271231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P05AtanValue.lo = N3.frac (11495809841) (17179869184) := rfl
  have hBridge37 : q11EdgeS004G037082P05AtanValue.hi = N3.frac (367865914913) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((596961271229 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1602061984323 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1602061984323) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2828353789427565291173 : Int) * (-1602061984323 : Int) * (7642841767441248044201824747520000 : Int) = (-4531198084257801748651257656280879 : Int) * 3475562046988328822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4531198084257801748651257656280879) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (186592816587921094829146112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (11495809841 : Int) * (186592816587921094829146112 : Int) = (128476154137601059007578125 : Int) * 1390224818795331529 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P05AtanValue.lo) = N3.frac (128476154137601059007578125) (186592816587921094829146112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (186592816587921094829146112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4531198084257801748651257656280879 : Int) * 186592816587921094829146112 + (128476154137601059007578125 : Int) * 7642841767441248044201824747520000) * (7642841767441248044201824747520000 : Int) = (731185189218337628299142343719121 : Int) * 7642841767441248044201824747520000 * 186592816587921094829146112 := rfl
  have hBridge57 : ((q11EdgeS004G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P05AtanValue.lo)) = N3.frac (731185189218337628299142343719121) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((596961271231 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1602061984321 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1602061984321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2828353789427565291173 : Int) * (-1602061984321 : Int) * (7642841767441248044201824747520000 : Int) = (-4531198084252145041072402525698533 : Int) * 3475562046988328822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4531198084252145041072402525698533) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (367865914913 : Int) * (5970970130813475034532675584 : Int) = (4111236932414409799806328125 : Int) * 1390224818795331529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P05AtanValue.hi) = N3.frac (4111236932414409799806328125) (5970970130813475034532675584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4531198084252145041072402525698533 : Int) * 5970970130813475034532675584 + (4111236932414409799806328125 : Int) * 7642841767441248044201824747520000) * (7642841767441248044201824747520000 : Int) = (731185189238299502679697474301467 : Int) * 7642841767441248044201824747520000 * 5970970130813475034532675584 := rfl
  have hBridge77 : ((q11EdgeS004G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P05AtanValue.hi)) = N3.frac (731185189238299502679697474301467) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7642841767441248044201824747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (105189488683 : Int) * 7642841767441248044201824747520000 ≤ (731185189218337628299142343719121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 936091746977512560134048129744896 rfl
  have hInt80 : (731185189218337628299142343719121 : Int) * 1099511627776 < ((105189488683 : Int)+1) * 7642841767441248044201824747520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6706750020463735484067776617775103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P05AtanValue.lo))) = N3.frac (105189488683) 1099511627776 := root129_rdn_cert (105189488683 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7642841767441248044201824747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((105189488686 : Int)-1) * 7642841767441248044201824747520000 < (731185189238299502679697474301467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7598721205719219780833887903547391 rfl
  have hInt84 : (731185189238299502679697474301467 : Int) * 1099511627776 ≤ (105189488686 : Int) * 7642841767441248044201824747520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44120561722028263367936843972608 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P05AtanValue.hi))) = N3.frac (105189488686) 1099511627776 := root129_rup_cert (105189488686 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P05.g.lo = N3.frac (105189488683) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105189488683 : Int) * 1099511627776 = (105189488683 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P05AtanValue.lo))) = q11EdgeS004G037082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P05.g.hi = N3.frac (52594744343) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105189488686 : Int) * 549755813888 = (52594744343 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P05AtanValue.hi))) = q11EdgeS004G037082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P05.l.lo = N3.frac (596961271229) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (596961271229 : Int) * 2199023255552 = (596961271229 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.lo) = q11EdgeS004G037082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P05.l.hi = N3.frac (596961271231) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (596961271231 : Int) * 2199023255552 = (596961271231 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P05LogValue.hi) = q11EdgeS004G037082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P05.a.lo = N3.frac (11495809841) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11495809841 : Int) * 17179869184 = (11495809841 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS004G037082P05AtanValue.lo = q11EdgeS004G037082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P05.a.hi = N3.frac (367865914913) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (367865914913 : Int) * 549755813888 = (367865914913 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G037082P05AtanValue.hi = q11EdgeS004G037082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P05_exact : edge (q11EdgeS004G037082X - pinnedEdge 5) q11EdgeS004G037082Y = q11EdgeS004G037082P05 := by
  rw [q11EdgeS004G037082P05U_exact]
  exact q11EdgeS004G037082P05AtU_exact

end Li2Lean.P0.Q11Data
end
