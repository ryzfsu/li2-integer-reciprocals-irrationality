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
def q11EdgeS004G037082P01U : Rat := ((4566134812921729702423 : Rat) / 3475562046988328822500)
def q11EdgeS004G037082P01LogArgument : Rat := ((33639449456304497453006332743280792132070929 : Rat) / 12079531542465702405874535531384236506250000)
def q11EdgeS004G037082P01AtanArgument : Rat := ((4566134812921729702423 : Rat) / 3576291700425000000000)
theorem q11EdgeS004G037082P01U_exact : q11EdgeS004G037082X - pinnedEdge 1 = q11EdgeS004G037082P01U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (12 : Int) * 6951124093976657645000) * (3475562046988328822500 : Int) = (4566134812921729702423 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 1) = N3.frac (4566134812921729702423) (3475562046988328822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P01U = N3.frac (4566134812921729702423) (3475562046988328822500) := rfl
  have hInt9 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4566134812921729702423 : Int) * 3475562046988328822500 = (4566134812921729702423 : Int) * 3475562046988328822500 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 1) = q11EdgeS004G037082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P01LogArgument_exact : q11EdgeS004G037082P01U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P01LogArgument := by
  have hBridge1 : q11EdgeS004G037082P01U = N3.frac (4566134812921729702423) (3475562046988328822500) := rfl
  have hInt2 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4566134812921729702423 : Int) * (4566134812921729702423 : Int) * (12079531542465702405874535531384236506250000 : Int) = (20849587129775759507825707743280792132070929 : Int) * 3475562046988328822500 * 3475562046988328822500 := rfl
  have hBridge6 : (q11EdgeS004G037082P01U * q11EdgeS004G037082P01U) = N3.frac (20849587129775759507825707743280792132070929) (12079531542465702405874535531384236506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01U ^ 2) = (q11EdgeS004G037082P01U * q11EdgeS004G037082P01U) := pow_two q11EdgeS004G037082P01U
  have hBridge8 : (q11EdgeS004G037082P01U ^ 2) = N3.frac (20849587129775759507825707743280792132070929) (12079531542465702405874535531384236506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((20849587129775759507825707743280792132070929 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 12079531542465702405874535531384236506250000) * (12079531542465702405874535531384236506250000 : Int) = (33639449456304497453006332743280792132070929 : Int) * 12079531542465702405874535531384236506250000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P01U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (33639449456304497453006332743280792132070929) (12079531542465702405874535531384236506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P01LogArgument = N3.frac (33639449456304497453006332743280792132070929) (12079531542465702405874535531384236506250000) := rfl
  have hInt23 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33639449456304497453006332743280792132070929 : Int) * 12079531542465702405874535531384236506250000 = (33639449456304497453006332743280792132070929 : Int) * 12079531542465702405874535531384236506250000 := rfl
  have hBridge26 : ((q11EdgeS004G037082P01U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P01AtanArgument_exact : q11EdgeS004G037082P01U / q11EdgeS004G037082Y = q11EdgeS004G037082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P01U = N3.frac (4566134812921729702423) (3475562046988328822500) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4566134812921729702423 : Int) * 1390224818795331529 * (3576291700425000000000 : Int) = (4566134812921729702423 : Int) * 3475562046988328822500 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P01U / q11EdgeS004G037082Y) = N3.frac (4566134812921729702423) (3576291700425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P01AtanArgument = N3.frac (4566134812921729702423) (3576291700425000000000) := rfl
  have hInt10 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4566134812921729702423 : Int) * 3576291700425000000000 = (4566134812921729702423 : Int) * 3576291700425000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P01U / q11EdgeS004G037082Y) = q11EdgeS004G037082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P01LogK : Int := 2
def q11EdgeS004G037082P01LogDown : Rat := ((765488415241 : Rat) / 1099511627776)
def q11EdgeS004G037082P01LogUp : Rat := ((382744207621 : Rat) / 549755813888)
def q11EdgeS004G037082P01LogY : Rat := ((-334023212535 : Rat) / 1865000043017)
theorem q11EdgeS004G037082P01LogK_exact : logRed q11EdgeS004G037082P01LogArgument = q11EdgeS004G037082P01LogK := by
  have hBridge1 : q11EdgeS004G037082P01LogArgument = N3.frac (33639449456304497453006332743280792132070929) (12079531542465702405874535531384236506250000) := rfl
  have hInt2 : (12079531542465702405874535531384236506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1734948250634262983989018185294877920697169 : Int) * 33639449456304497453006332743280792132070929 + (-4831537032817918734391183454904453780466630 : Int) * 12079531542465702405874535531384236506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P01LogArgument.num = (33639449456304497453006332743280792132070929 : Int) ∧ q11EdgeS004G037082P01LogArgument.den = (12079531542465702405874535531384236506250000 : Nat) := N3.canonical hInt2 (1734948250634262983989018185294877920697169) (-4831537032817918734391183454904453780466630) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33639449456304497453006332743280792132070929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33639449456304497453006332743280792132070929 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33639449456304497453006332743280792132070929 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 12079531542465702405874535531384236506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (12079531542465702405874535531384236506250000 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 12079531542465702405874535531384236506250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24159063084931404811749071062768473012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33639449456304497453006332743280792132070929 : Int) * 1 * (24159063084931404811749071062768473012500000 : Int) = (33639449456304497453006332743280792132070929 : Int) * 12079531542465702405874535531384236506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P01LogArgument / pow2z (1 : Int)) = N3.frac (33639449456304497453006332743280792132070929) (24159063084931404811749071062768473012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24159063084931404811749071062768473012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24159063084931404811749071062768473012499999 rfl
  have hInt41 : (4 : Int) * 24159063084931404811749071062768473012500000 < (33639449456304497453006332743280792132070929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4282096029187873112022713978768484346212786 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G037082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 143 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33639449456304497453006332743280792132070929 : Int) - (Nat.log2 12079531542465702405874535531384236506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G037082P01LogArgument (1) he hBridge42
theorem q11EdgeS004G037082P01LogDown_exact : rdn (q11EdgeS004G037082P01LogArgument / pow2z q11EdgeS004G037082P01LogK) = q11EdgeS004G037082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogArgument = N3.frac (33639449456304497453006332743280792132070929) (12079531542465702405874535531384236506250000) := rfl
  have hInt10 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33639449456304497453006332743280792132070929 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (33639449456304497453006332743280792132070929 : Int) * 12079531542465702405874535531384236506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P01LogArgument / pow2z q11EdgeS004G037082P01LogK) = N3.frac (33639449456304497453006332743280792132070929) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48318126169862809623498142125536946025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (765488415241 : Int) * 48318126169862809623498142125536946025000000 ≤ (33639449456304497453006332743280792132070929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6864866989362289015891194895796351653523904 rfl
  have hInt18 : (33639449456304497453006332743280792132070929 : Int) * 1099511627776 < ((765488415241 : Int)+1) * 48318126169862809623498142125536946025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41453259180500520607606947229740594371476095 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P01LogArgument / pow2z q11EdgeS004G037082P01LogK)) = N3.frac (765488415241) 1099511627776 := root129_rdn_cert (765488415241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P01LogDown = N3.frac (765488415241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (765488415241 : Int) * 1099511627776 = (765488415241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P01LogArgument / pow2z q11EdgeS004G037082P01LogK)) = q11EdgeS004G037082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P01LogUp_exact : rup (q11EdgeS004G037082P01LogArgument / pow2z q11EdgeS004G037082P01LogK) = q11EdgeS004G037082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G037082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogArgument = N3.frac (33639449456304497453006332743280792132070929) (12079531542465702405874535531384236506250000) := rfl
  have hInt10 : (12079531542465702405874535531384236506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33639449456304497453006332743280792132070929 : Int) * 1 * (48318126169862809623498142125536946025000000 : Int) = (33639449456304497453006332743280792132070929 : Int) * 12079531542465702405874535531384236506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P01LogArgument / pow2z q11EdgeS004G037082P01LogK) = N3.frac (33639449456304497453006332743280792132070929) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48318126169862809623498142125536946025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((765488415242 : Int)-1) * 48318126169862809623498142125536946025000000 < (33639449456304497453006332743280792132070929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6864866989362289015891194895796351653523903 rfl
  have hInt18 : (33639449456304497453006332743280792132070929 : Int) * 1099511627776 ≤ (765488415242 : Int) * 48318126169862809623498142125536946025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41453259180500520607606947229740594371476096 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P01LogArgument / pow2z q11EdgeS004G037082P01LogK)) = N3.frac (765488415242) 1099511627776 := root129_rup_cert (765488415242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P01LogUp = N3.frac (382744207621) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (765488415242 : Int) * 549755813888 = (382744207621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P01LogArgument / pow2z q11EdgeS004G037082P01LogK)) = q11EdgeS004G037082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P01LogY_exact : logCoordinate q11EdgeS004G037082P01LogDown = q11EdgeS004G037082P01LogY := by
  have hBridge1 : q11EdgeS004G037082P01LogDown = N3.frac (765488415241) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((765488415241 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-334023212535 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P01LogDown - (1 : Rat)) = N3.frac (-334023212535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((765488415241 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1865000043017 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P01LogDown + (1 : Rat)) = N3.frac (1865000043017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-334023212535 : Int) * 1099511627776 * (1865000043017 : Int) = (-334023212535 : Int) * 1099511627776 * (1865000043017 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P01LogDown - (1 : Rat)) / (q11EdgeS004G037082P01LogDown + (1 : Rat))) = N3.frac (-334023212535) (1865000043017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P01LogDown = ((q11EdgeS004G037082P01LogDown - (1 : Rat)) / (q11EdgeS004G037082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P01LogDown = N3.frac (-334023212535) (1865000043017) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt23 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-334023212535 : Int) * 1865000043017 = (-334023212535 : Int) * 1865000043017 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P01LogDown = q11EdgeS004G037082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P01LogH0 : Rat := ((39626769952354686852890243076591604271354901083994427760902780431914139890177326979980404646435232868575545730137588151456348 : Rat) / 39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573)
def q11EdgeS004G037082P01LogH1 : Rat := ((11491938563783393950551209013232485956262867526717219410964003005922449824333567330957939274825742637 : Rat) / 33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871)
def q11EdgeS004G037082P01LogH2 : Rat := ((3316279858466264361880633260523803267659845115525895255691858882877038894688 : Rat) / 16200700989724288778479518222703893904871244497243936043995287896443663774065)
def q11EdgeS004G037082P01LogH3 : Rat := ((136485851812137633422632327786454908639034466017431 : Rat) / 931549870544459521158323887145403018368051856203117)
def q11EdgeS004G037082P01LogH4 : Rat := ((39264620323597346385221204 : Rat) / 344344290884887773195766611)
def q11EdgeS004G037082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P01LogP1 : Rat := ((111571506512201781126225 : Rat) / 3478225160453411850462289)
def q11EdgeS004G037082P01LogP2 : Rat := ((12448201065402284454621263278577300629382750625 : Rat) / 12098050266811162612445764768122117121663011119521)
def q11EdgeS004G037082P01LogP3 : Rat := ((1388864546233728129958904762219395055676742823534376822747700822640625 : Rat) / 42079742830452698125920826552477646506159076616218015698689059471282243569)
def q11EdgeS004G037082P01LogP4 : Rat := ((154957709764682569778060540214492617993026459867787640281529425056573817494271784290937890625 : Rat) / 146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441)
def q11EdgeS004G037082P01LogP5 : Rat := ((17288865124126154862799340285930945209285592261252756944972120715674283830424236102948077934575196960631838369140625 : Rat) / 509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449)
def q11EdgeS004G037082P01LogP6 : Rat := ((1928944727785019542260235361208242806639204819491047191898051917813046123726349372084270288955728265855155417346772191364967362597900390625 : Rat) / 1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761)
theorem q11EdgeS004G037082P01LogH6_exact : hsum (q11EdgeS004G037082P01LogY ^ 2) 6 0 = q11EdgeS004G037082P01LogH6 := by
  have hBridge1 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt2 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge6 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge8 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P01LogH5_exact : hsum (q11EdgeS004G037082P01LogY ^ 2) 5 1 = q11EdgeS004G037082P01LogH5 := by
  have hBridge1 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt2 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge6 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge8 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111571506512201781126225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3478225160453411850462289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH6)) = q11EdgeS004G037082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 5 0 q11EdgeS004G037082P01LogH6 q11EdgeS004G037082P01LogH5 q11EdgeS004G037082P01LogH6_exact hBridge32
theorem q11EdgeS004G037082P01LogH4_exact : hsum (q11EdgeS004G037082P01LogY ^ 2) 4 2 = q11EdgeS004G037082P01LogH4 := by
  have hBridge1 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt2 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge6 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge8 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogH4 = N3.frac (39264620323597346385221204) (344344290884887773195766611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38260476764987530355085179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111571506512201781126225 : Int) * (1 : Int) * (38260476764987530355085179 : Int) = (111571506512201781126225 : Int) * 3478225160453411850462289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH5) = N3.frac (111571506512201781126225) (38260476764987530355085179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38260476764987530355085179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (344344290884887773195766611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38260476764987530355085179 + (111571506512201781126225 : Int) * 9) * (344344290884887773195766611 : Int) = (39264620323597346385221204 : Int) * 9 * 38260476764987530355085179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH5)) = N3.frac (39264620323597346385221204) (344344290884887773195766611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344344290884887773195766611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344344290884887773195766611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39264620323597346385221204 : Int) * 344344290884887773195766611 = (39264620323597346385221204 : Int) * 344344290884887773195766611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH5)) = q11EdgeS004G037082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 4 1 q11EdgeS004G037082P01LogH5 q11EdgeS004G037082P01LogH4 q11EdgeS004G037082P01LogH5_exact hBridge32
theorem q11EdgeS004G037082P01LogH3_exact : hsum (q11EdgeS004G037082P01LogY ^ 2) 3 3 = q11EdgeS004G037082P01LogH3 := by
  have hBridge1 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt2 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge6 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge8 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogH3 = N3.frac (136485851812137633422632327786454908639034466017431) (931549870544459521158323887145403018368051856203117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P01LogH4 = N3.frac (39264620323597346385221204) (344344290884887773195766611) := rfl
  have hInt19 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (344344290884887773195766611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133078552934922788736903412449343288338293122314731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111571506512201781126225 : Int) * (39264620323597346385221204 : Int) * (133078552934922788736903412449343288338293122314731 : Int) = (486756982459263526532702191015945757248763386100 : Int) * 3478225160453411850462289 * 344344290884887773195766611 := rfl
  have hBridge23 : ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH4) = N3.frac (486756982459263526532702191015945757248763386100) (133078552934922788736903412449343288338293122314731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133078552934922788736903412449343288338293122314731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (931549870544459521158323887145403018368051856203117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133078552934922788736903412449343288338293122314731 + (486756982459263526532702191015945757248763386100 : Int) * 7) * (931549870544459521158323887145403018368051856203117 : Int) = (136485851812137633422632327786454908639034466017431 : Int) * 7 * 133078552934922788736903412449343288338293122314731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH4)) = N3.frac (136485851812137633422632327786454908639034466017431) (931549870544459521158323887145403018368051856203117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (931549870544459521158323887145403018368051856203117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (931549870544459521158323887145403018368051856203117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136485851812137633422632327786454908639034466017431 : Int) * 931549870544459521158323887145403018368051856203117 = (136485851812137633422632327786454908639034466017431 : Int) * 931549870544459521158323887145403018368051856203117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH4)) = q11EdgeS004G037082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 3 2 q11EdgeS004G037082P01LogH4 q11EdgeS004G037082P01LogH3 q11EdgeS004G037082P01LogH4_exact hBridge32
theorem q11EdgeS004G037082P01LogH2_exact : hsum (q11EdgeS004G037082P01LogY ^ 2) 2 4 = q11EdgeS004G037082P01LogH2 := by
  have hBridge1 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt2 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge6 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge8 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogH2 = N3.frac (3316279858466264361880633260523803267659845115525895255691858882877038894688) (16200700989724288778479518222703893904871244497243936043995287896443663774065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P01LogH3 = N3.frac (136485851812137633422632327786454908639034466017431) (931549870544459521158323887145403018368051856203117) := rfl
  have hInt19 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (931549870544459521158323887145403018368051856203117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3240140197944857755695903644540778780974248899448787208799057579288732754813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111571506512201781126225 : Int) * (136485851812137633422632327786454908639034466017431 : Int) * (3240140197944857755695903644540778780974248899448787208799057579288732754813 : Int) = (15227932104281321236945923196604897337119243215421609378560260717661227975 : Int) * 3478225160453411850462289 * 931549870544459521158323887145403018368051856203117 := rfl
  have hBridge23 : ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH3) = N3.frac (15227932104281321236945923196604897337119243215421609378560260717661227975) (3240140197944857755695903644540778780974248899448787208799057579288732754813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3240140197944857755695903644540778780974248899448787208799057579288732754813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16200700989724288778479518222703893904871244497243936043995287896443663774065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3240140197944857755695903644540778780974248899448787208799057579288732754813 + (15227932104281321236945923196604897337119243215421609378560260717661227975 : Int) * 5) * (16200700989724288778479518222703893904871244497243936043995287896443663774065 : Int) = (3316279858466264361880633260523803267659845115525895255691858882877038894688 : Int) * 5 * 3240140197944857755695903644540778780974248899448787208799057579288732754813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH3)) = N3.frac (3316279858466264361880633260523803267659845115525895255691858882877038894688) (16200700989724288778479518222703893904871244497243936043995287896443663774065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16200700989724288778479518222703893904871244497243936043995287896443663774065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16200700989724288778479518222703893904871244497243936043995287896443663774065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3316279858466264361880633260523803267659845115525895255691858882877038894688 : Int) * 16200700989724288778479518222703893904871244497243936043995287896443663774065 = (3316279858466264361880633260523803267659845115525895255691858882877038894688 : Int) * 16200700989724288778479518222703893904871244497243936043995287896443663774065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH3)) = q11EdgeS004G037082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 2 3 q11EdgeS004G037082P01LogH3 q11EdgeS004G037082P01LogH2 q11EdgeS004G037082P01LogH3_exact hBridge32
theorem q11EdgeS004G037082P01LogH1_exact : hsum (q11EdgeS004G037082P01LogY ^ 2) 1 5 = q11EdgeS004G037082P01LogH1 := by
  have hBridge1 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt2 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge6 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge8 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogH1 = N3.frac (11491938563783393950551209013232485956262867526717219410964003005922449824333567330957939274825742637) (33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P01LogH2 = N3.frac (3316279858466264361880633260523803267659845115525895255691858882877038894688) (16200700989724288778479518222703893904871244497243936043995287896443663774065) := rfl
  have hInt19 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16200700989724288778479518222703893904871244497243936043995287896443663774065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11269937159888302501390050690342091457894642341618472878868398594645962537557021226867167710539746957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111571506512201781126225 : Int) * (3316279858466264361880633260523803267659845115525895255691858882877038894688 : Int) * (11269937159888302501390050690342091457894642341618472878868398594645962537557021226867167710539746957 : Int) = (74000467965030483053719440963464832789408395032915510698534803758829095592182034696923854761998560 : Int) * 3478225160453411850462289 * 16200700989724288778479518222703893904871244497243936043995287896443663774065 := rfl
  have hBridge23 : ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH2) = N3.frac (74000467965030483053719440963464832789408395032915510698534803758829095592182034696923854761998560) (11269937159888302501390050690342091457894642341618472878868398594645962537557021226867167710539746957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11269937159888302501390050690342091457894642341618472878868398594645962537557021226867167710539746957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11269937159888302501390050690342091457894642341618472878868398594645962537557021226867167710539746957 + (74000467965030483053719440963464832789408395032915510698534803758829095592182034696923854761998560 : Int) * 3) * (33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871 : Int) = (11491938563783393950551209013232485956262867526717219410964003005922449824333567330957939274825742637 : Int) * 3 * 11269937159888302501390050690342091457894642341618472878868398594645962537557021226867167710539746957 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH2)) = N3.frac (11491938563783393950551209013232485956262867526717219410964003005922449824333567330957939274825742637) (33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11491938563783393950551209013232485956262867526717219410964003005922449824333567330957939274825742637 : Int) * 33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871 = (11491938563783393950551209013232485956262867526717219410964003005922449824333567330957939274825742637 : Int) * 33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH2)) = q11EdgeS004G037082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 1 4 q11EdgeS004G037082P01LogH2 q11EdgeS004G037082P01LogH1 q11EdgeS004G037082P01LogH2_exact hBridge32
theorem q11EdgeS004G037082P01LogH0_exact : hsum (q11EdgeS004G037082P01LogY ^ 2) 0 6 = q11EdgeS004G037082P01LogH0 := by
  have hBridge1 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt2 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge6 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge8 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P01LogH0 = N3.frac (39626769952354686852890243076591604271354901083994427760902780431914139890177326979980404646435232868575545730137588151456348) (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P01LogH1 = N3.frac (11491938563783393950551209013232485956262867526717219410964003005922449824333567330957939274825742637) (33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871) := rfl
  have hInt19 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (111571506512201781126225 : Int) * (11491938563783393950551209013232485956262867526717219410964003005922449824333567330957939274825742637 : Int) * (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 : Int) = (427390966102327240605764781545878825317785497794978265664864015460902977594031726932243087208477820861420350094638620451775 : Int) * 3478225160453411850462289 * 33809811479664907504170152071026274373683927024855418636605195783937887612671063680601503131619240871 := rfl
  have hBridge23 : ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH1) = N3.frac (427390966102327240605764781545878825317785497794978265664864015460902977594031726932243087208477820861420350094638620451775) (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 + (427390966102327240605764781545878825317785497794978265664864015460902977594031726932243087208477820861420350094638620451775 : Int) * 1) * (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 : Int) = (39626769952354686852890243076591604271354901083994427760902780431914139890177326979980404646435232868575545730137588151456348 : Int) * 1 * 39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH1)) = N3.frac (39626769952354686852890243076591604271354901083994427760902780431914139890177326979980404646435232868575545730137588151456348) (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39626769952354686852890243076591604271354901083994427760902780431914139890177326979980404646435232868575545730137588151456348 : Int) * 39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 = (39626769952354686852890243076591604271354901083994427760902780431914139890177326979980404646435232868575545730137588151456348 : Int) * 39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P01LogY ^ 2) * q11EdgeS004G037082P01LogH1)) = q11EdgeS004G037082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 0 5 q11EdgeS004G037082P01LogH1 q11EdgeS004G037082P01LogH0 q11EdgeS004G037082P01LogH1_exact hBridge32
theorem q11EdgeS004G037082P01LogP0_exact : (q11EdgeS004G037082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P01LogP0 := by
  have hBridge1 : q11EdgeS004G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P01LogP1_exact : (q11EdgeS004G037082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P01LogP1 := by
  have hBridge1 : q11EdgeS004G037082P01LogP1 = N3.frac (111571506512201781126225) (3478225160453411850462289) := rfl
  have hBridge2 : q11EdgeS004G037082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt4 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge8 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge10 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (111571506512201781126225 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1 * 3478225160453411850462289 := rfl
  have hBridge15 : (q11EdgeS004G037082P01LogP0 * (q11EdgeS004G037082P01LogY ^ 2)) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111571506512201781126225 : Int) * 3478225160453411850462289 = (111571506512201781126225 : Int) * 3478225160453411850462289 := rfl
  have hBridge19 : (q11EdgeS004G037082P01LogP0 * (q11EdgeS004G037082P01LogY ^ 2)) = q11EdgeS004G037082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 0 q11EdgeS004G037082P01LogP0 q11EdgeS004G037082P01LogP1 q11EdgeS004G037082P01LogP0_exact hBridge19
theorem q11EdgeS004G037082P01LogP2_exact : (q11EdgeS004G037082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P01LogP2 := by
  have hBridge1 : q11EdgeS004G037082P01LogP2 = N3.frac (12448201065402284454621263278577300629382750625) (12098050266811162612445764768122117121663011119521) := rfl
  have hBridge2 : q11EdgeS004G037082P01LogP1 = N3.frac (111571506512201781126225) (3478225160453411850462289) := rfl
  have hBridge3 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt4 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge8 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge10 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge9.trans hBridge8
  have hInt11 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12098050266811162612445764768122117121663011119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111571506512201781126225 : Int) * (111571506512201781126225 : Int) * (12098050266811162612445764768122117121663011119521 : Int) = (12448201065402284454621263278577300629382750625 : Int) * 3478225160453411850462289 * 3478225160453411850462289 := rfl
  have hBridge15 : (q11EdgeS004G037082P01LogP1 * (q11EdgeS004G037082P01LogY ^ 2)) = N3.frac (12448201065402284454621263278577300629382750625) (12098050266811162612445764768122117121663011119521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12098050266811162612445764768122117121663011119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12098050266811162612445764768122117121663011119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12448201065402284454621263278577300629382750625 : Int) * 12098050266811162612445764768122117121663011119521 = (12448201065402284454621263278577300629382750625 : Int) * 12098050266811162612445764768122117121663011119521 := rfl
  have hBridge19 : (q11EdgeS004G037082P01LogP1 * (q11EdgeS004G037082P01LogY ^ 2)) = q11EdgeS004G037082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 1 q11EdgeS004G037082P01LogP1 q11EdgeS004G037082P01LogP2 q11EdgeS004G037082P01LogP1_exact hBridge19
theorem q11EdgeS004G037082P01LogP3_exact : (q11EdgeS004G037082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P01LogP3 := by
  have hBridge1 : q11EdgeS004G037082P01LogP3 = N3.frac (1388864546233728129958904762219395055676742823534376822747700822640625) (42079742830452698125920826552477646506159076616218015698689059471282243569) := rfl
  have hBridge2 : q11EdgeS004G037082P01LogP2 = N3.frac (12448201065402284454621263278577300629382750625) (12098050266811162612445764768122117121663011119521) := rfl
  have hBridge3 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt4 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge8 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge10 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge9.trans hBridge8
  have hInt11 : (12098050266811162612445764768122117121663011119521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42079742830452698125920826552477646506159076616218015698689059471282243569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12448201065402284454621263278577300629382750625 : Int) * (111571506512201781126225 : Int) * (42079742830452698125920826552477646506159076616218015698689059471282243569 : Int) = (1388864546233728129958904762219395055676742823534376822747700822640625 : Int) * 12098050266811162612445764768122117121663011119521 * 3478225160453411850462289 := rfl
  have hBridge15 : (q11EdgeS004G037082P01LogP2 * (q11EdgeS004G037082P01LogY ^ 2)) = N3.frac (1388864546233728129958904762219395055676742823534376822747700822640625) (42079742830452698125920826552477646506159076616218015698689059471282243569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42079742830452698125920826552477646506159076616218015698689059471282243569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42079742830452698125920826552477646506159076616218015698689059471282243569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1388864546233728129958904762219395055676742823534376822747700822640625 : Int) * 42079742830452698125920826552477646506159076616218015698689059471282243569 = (1388864546233728129958904762219395055676742823534376822747700822640625 : Int) * 42079742830452698125920826552477646506159076616218015698689059471282243569 := rfl
  have hBridge19 : (q11EdgeS004G037082P01LogP2 * (q11EdgeS004G037082P01LogY ^ 2)) = q11EdgeS004G037082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 2 q11EdgeS004G037082P01LogP2 q11EdgeS004G037082P01LogP3 q11EdgeS004G037082P01LogP2_exact hBridge19
theorem q11EdgeS004G037082P01LogP4_exact : (q11EdgeS004G037082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P01LogP4 := by
  have hBridge1 : q11EdgeS004G037082P01LogP4 = N3.frac (154957709764682569778060540214492617993026459867787640281529425056573817494271784290937890625) (146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441) := rfl
  have hBridge2 : q11EdgeS004G037082P01LogP3 = N3.frac (1388864546233728129958904762219395055676742823534376822747700822640625) (42079742830452698125920826552477646506159076616218015698689059471282243569) := rfl
  have hBridge3 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt4 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge8 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge10 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge9.trans hBridge8
  have hInt11 : (42079742830452698125920826552477646506159076616218015698689059471282243569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1388864546233728129958904762219395055676742823534376822747700822640625 : Int) * (111571506512201781126225 : Int) * (146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441 : Int) = (154957709764682569778060540214492617993026459867787640281529425056573817494271784290937890625 : Int) * 42079742830452698125920826552477646506159076616218015698689059471282243569 * 3478225160453411850462289 := rfl
  have hBridge15 : (q11EdgeS004G037082P01LogP3 * (q11EdgeS004G037082P01LogY ^ 2)) = N3.frac (154957709764682569778060540214492617993026459867787640281529425056573817494271784290937890625) (146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154957709764682569778060540214492617993026459867787640281529425056573817494271784290937890625 : Int) * 146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441 = (154957709764682569778060540214492617993026459867787640281529425056573817494271784290937890625 : Int) * 146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441 := rfl
  have hBridge19 : (q11EdgeS004G037082P01LogP3 * (q11EdgeS004G037082P01LogY ^ 2)) = q11EdgeS004G037082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 3 q11EdgeS004G037082P01LogP3 q11EdgeS004G037082P01LogP4 q11EdgeS004G037082P01LogP3_exact hBridge19
theorem q11EdgeS004G037082P01LogP5_exact : (q11EdgeS004G037082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P01LogP5 := by
  have hBridge1 : q11EdgeS004G037082P01LogP5 = N3.frac (17288865124126154862799340285930945209285592261252756944972120715674283830424236102948077934575196960631838369140625) (509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449) := rfl
  have hBridge2 : q11EdgeS004G037082P01LogP4 = N3.frac (154957709764682569778060540214492617993026459867787640281529425056573817494271784290937890625) (146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441) := rfl
  have hBridge3 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt4 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge8 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge10 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge9.trans hBridge8
  have hInt11 : (146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154957709764682569778060540214492617993026459867787640281529425056573817494271784290937890625 : Int) * (111571506512201781126225 : Int) * (509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449 : Int) = (17288865124126154862799340285930945209285592261252756944972120715674283830424236102948077934575196960631838369140625 : Int) * 146362820258289642875195463510936252699930420021019128296992189540856656331909366582690489747269441 * 3478225160453411850462289 := rfl
  have hBridge15 : (q11EdgeS004G037082P01LogP4 * (q11EdgeS004G037082P01LogY ^ 2)) = N3.frac (17288865124126154862799340285930945209285592261252756944972120715674283830424236102948077934575196960631838369140625) (509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17288865124126154862799340285930945209285592261252756944972120715674283830424236102948077934575196960631838369140625 : Int) * 509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449 = (17288865124126154862799340285930945209285592261252756944972120715674283830424236102948077934575196960631838369140625 : Int) * 509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449 := rfl
  have hBridge19 : (q11EdgeS004G037082P01LogP4 * (q11EdgeS004G037082P01LogY ^ 2)) = q11EdgeS004G037082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 4 q11EdgeS004G037082P01LogP4 q11EdgeS004G037082P01LogP5 q11EdgeS004G037082P01LogP4_exact hBridge19
theorem q11EdgeS004G037082P01LogP6_exact : (q11EdgeS004G037082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P01LogP6 := by
  have hBridge1 : q11EdgeS004G037082P01LogP6 = N3.frac (1928944727785019542260235361208242806639204819491047191898051917813046123726349372084270288955728265855155417346772191364967362597900390625) (1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761) := rfl
  have hBridge2 : q11EdgeS004G037082P01LogP5 = N3.frac (17288865124126154862799340285930945209285592261252756944972120715674283830424236102948077934575196960631838369140625) (509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449) := rfl
  have hBridge3 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hInt4 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge8 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge10 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge9.trans hBridge8
  have hInt11 : (509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17288865124126154862799340285930945209285592261252756944972120715674283830424236102948077934575196960631838369140625 : Int) * (111571506512201781126225 : Int) * (1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761 : Int) = (1928944727785019542260235361208242806639204819491047191898051917813046123726349372084270288955728265855155417346772191364967362597900390625 : Int) * 509082843977303371588110107727866564234248254366226616821271641772119959903679159130495604665282533087196433507051292610449 * 3478225160453411850462289 := rfl
  have hBridge15 : (q11EdgeS004G037082P01LogP5 * (q11EdgeS004G037082P01LogY ^ 2)) = N3.frac (1928944727785019542260235361208242806639204819491047191898051917813046123726349372084270288955728265855155417346772191364967362597900390625) (1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1928944727785019542260235361208242806639204819491047191898051917813046123726349372084270288955728265855155417346772191364967362597900390625 : Int) * 1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761 = (1928944727785019542260235361208242806639204819491047191898051917813046123726349372084270288955728265855155417346772191364967362597900390625 : Int) * 1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761 := rfl
  have hBridge19 : (q11EdgeS004G037082P01LogP5 * (q11EdgeS004G037082P01LogY ^ 2)) = q11EdgeS004G037082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01LogY ^ 2) 5 q11EdgeS004G037082P01LogP5 q11EdgeS004G037082P01LogP6 q11EdgeS004G037082P01LogP5_exact hBridge19
def q11EdgeS004G037082P01LogPositive : QI := ⟨((1126105577853 : Rat) / 1099511627776), ((563052789371 : Rat) / 549755813888)⟩
theorem q11EdgeS004G037082P01LogPositive_exact : logPos q11EdgeS004G037082P01LogArgument q11EdgeS004G037082P01LogK = q11EdgeS004G037082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P01LogArgument q11EdgeS004G037082P01LogK q11EdgeS004G037082P01LogDown q11EdgeS004G037082P01LogUp q11EdgeS004G037082P01LogY q11EdgeS004G037082P01LogH0 q11EdgeS004G037082P01LogP6 q11EdgeS004G037082P01LogPositive
    q11EdgeS004G037082P01LogDown_exact q11EdgeS004G037082P01LogUp_exact q11EdgeS004G037082P01LogY_exact q11EdgeS004G037082P01LogH0_exact q11EdgeS004G037082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P01LogDown = N3.frac (765488415241) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P01LogUp = N3.frac (382744207621) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P01LogY = N3.frac (-334023212535) (1865000043017) := rfl
  have hBridge7 : q11EdgeS004G037082P01LogH0 = N3.frac (39626769952354686852890243076591604271354901083994427760902780431914139890177326979980404646435232868575545730137588151456348) (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573) := rfl
  have hBridge8 : q11EdgeS004G037082P01LogP6 = N3.frac (1928944727785019542260235361208242806639204819491047191898051917813046123726349372084270288955728265855155417346772191364967362597900390625) (1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (765488415241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765488415240 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1865000043017 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865000043016 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-334023212535 : Int) * 1 < (0 : Int) * 1865000043017 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 334023212534 rfl
  have hBridge16 : q11EdgeS004G037082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082P01LogY) = N3.frac (334023212535) (1865000043017) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-334023212535) (1865000043017))
  have hInt18 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-334023212535 : Int) * (39626769952354686852890243076591604271354901083994427760902780431914139890177326979980404646435232868575545730137588151456348 : Int) * (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 : Int) = (-13236261001870921390366327942200169716927391937192972630735733591681695845408422848672184391351537318572427234121359361906201497778922180 : Int) * 1865000043017 * 39199378986252359612284478295045725446037115586199449495237916416453236912583295253048161559226755047714125380042949531004573 := rfl
  have hBridge22 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0) = N3.frac (-13236261001870921390366327942200169716927391937192972630735733591681695845408422848672184391351537318572427234121359361906201497778922180) (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13236261001870921390366327942200169716927391937192972630735733591681695845408422848672184391351537318572427234121359361906201497778922180 : Int) * (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 : Int) = (-26472522003741842780732655884400339433854783874385945261471467183363391690816845697344368782703074637144854468242718723812402995557844360 : Int) * 1 * 73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) = N3.frac (-26472522003741842780732655884400339433854783874385945261471467183363391690816845697344368782703074637144854468242718723812402995557844360) (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3302364447373077259854432660370286081137970087019329798738524787251839328071171508562504805805622785222274177520244458443241421036985801375133814396978995304937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (334023212535 : Int) * (1928944727785019542260235361208242806639204819491047191898051917813046123726349372084270288955728265855155417346772191364967362597900390625 : Int) * (3302364447373077259854432660370286081137970087019329798738524787251839328071171508562504805805622785222274177520244458443241421036985801375133814396978995304937 : Int) = (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375 : Int) * 1865000043017 * 1770704756677035250336947612131801957139005521056691313374174026721177061987291063300378088907913423415851175571353586536366857373776245430241857761 := rfl
  have hBridge32 : ((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) = N3.frac (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375) (3302364447373077259854432660370286081137970087019329798738524787251839328071171508562504805805622785222274177520244458443241421036985801375133814396978995304937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1865000043017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-334023212535 : Int) * (-334023212535 : Int) * (3478225160453411850462289 : Int) = (111571506512201781126225 : Int) * 1865000043017 * 1865000043017 := rfl
  have hBridge37 : (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) = N3.frac (111571506512201781126225) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082P01LogY ^ 2) = (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogY) := pow_two q11EdgeS004G037082P01LogY
  have hBridge39 : (q11EdgeS004G037082P01LogY ^ 2) = N3.frac (111571506512201781126225) (3478225160453411850462289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3478225160453411850462289 - (111571506512201781126225 : Int) * 1) * (3478225160453411850462289 : Int) = (3366653653941210069336064 : Int) * 1 * 3478225160453411850462289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2)) = N3.frac (3366653653941210069336064) (3478225160453411850462289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3302364447373077259854432660370286081137970087019329798738524787251839328071171508562504805805622785222274177520244458443241421036985801375133814396978995304937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3478225160453411850462289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3196434049124299475808232863508518496815998234968087119909618896068363101379394473022713796384254874623754823925785078194039582909949457152222626861038029504512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3366653653941210069336064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375 : Int) * 3478225160453411850462289 * (3196434049124299475808232863508518496815998234968087119909618896068363101379394473022713796384254874623754823925785078194039582909949457152222626861038029504512 : Int) = (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375 : Int) * 3302364447373077259854432660370286081137970087019329798738524787251839328071171508562504805805622785222274177520244458443241421036985801375133814396978995304937 * (3366653653941210069336064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))) = N3.frac (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375) (3196434049124299475808232863508518496815998234968087119909618896068363101379394473022713796384254874623754823925785078194039582909949457152222626861038029504512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3196434049124299475808232863508518496815998234968087119909618896068363101379394473022713796384254874623754823925785078194039582909949457152222626861038029504512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375 : Int) * (1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256 : Int) = (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375 : Int) * 1 * 3196434049124299475808232863508518496815998234968087119909618896068363101379394473022713796384254874623754823925785078194039582909949457152222626861038029504512 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2)))) = N3.frac (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375) (1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G037082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G037082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G037082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((382744207621 : Int) * 1099511627776 - (765488415241 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G037082P01LogUp - q11EdgeS004G037082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (765488415241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (765488415241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (765488415241 : Int) = (1 : Int) * 1099511627776 * (765488415241 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082P01LogUp - q11EdgeS004G037082P01LogDown) / q11EdgeS004G037082P01LogDown) = N3.frac (1) (765488415241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26472522003741842780732655884400339433854783874385945261471467183363391690816845697344368782703074637144854468242718723812402995557844360 : Int) * 1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256 - (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375 : Int) * 73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741) * (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) = (-4051082410552757064228951011298014074042838159386248392675272026430882046022657514186581773421802817000311901259755202915399894421585672095526600905912377526945 : Int) * 73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 * 1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) = N3.frac (-4051082410552757064228951011298014074042838159386248392675272026430882046022657514186581773421802817000311901259755202915399894421585672095526600905912377526945) (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4051082410552757064228951011298014074042838159386248392675272026430882046022657514186581773421802817000311901259755202915399894421585672095526600905912377526945 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792) * (5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 : Int) = (5463653722964033251938969199512219638190725400061518418506129838328093665777425289393670405334330737173350782602524063648622930180210678959480251842050711588157346144712271339 : Int) * 11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) + ((q11EdgeS004G037082P01LogK : Rat) * L2.lo)) = N3.frac (5463653722964033251938969199512219638190725400061518418506129838328093665777425289393670405334330737173350782602524063648622930180210678959480251842050711588157346144712271339) (5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26472522003741842780732655884400339433854783874385945261471467183363391690816845697344368782703074637144854468242718723812402995557844360 : Int) * 1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256 + (644312314777203302353519010335983381395932020484254366709077925796131457781204302491368010658245085751443561493877513472528185110376891922493896484375 : Int) * 73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741) * (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) = (-4051082401532384657348104778348747929339070819843200105895710892503791084876817105249721538542650667784880700739545342001114705806191080550250113990997826745695 : Int) * 73106843495600336528528305461901680774841192080440574480160433053334737328536737915530433208330663957244165721298632348631088620223716741 * 1598217024562149737904116431754259248407999117484043559954809448034181550689697236511356898192127437311877411962892539097019791454974728576111313430519014752256 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) = N3.frac (-4051082401532384657348104778348747929339070819843200105895710892503791084876817105249721538542650667784880700739545342001114705806191080550250113990997826745695) (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (765488415241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4051082401532384657348104778348747929339070819843200105895710892503791084876817105249721538542650667784880700739545342001114705806191080550250113990997826745695 : Int) * 765488415241 + (1 : Int) * 11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792) * (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) = (-4051082401517769780167484268546781465666324189192069930613481529598715128010616896001520662469610310728997410839311817215786676641419091791315370596965526418783 : Int) * 11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 * 765488415241 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) + ((q11EdgeS004G037082P01LogUp - q11EdgeS004G037082P01LogDown) / q11EdgeS004G037082P01LogDown)) = N3.frac (-4051082401517769780167484268546781465666324189192069930613481529598715128010616896001520662469610310728997410839311817215786676641419091791315370596965526418783) (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4051082401517769780167484268546781465666324189192069930613481529598715128010616896001520662469610310728997410839311817215786676641419091791315370596965526418783 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792) * (5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 : Int) = (5463653727272250912882878740210796901406349065031314642880663722603979976283963656883265652918601342061538900104323251223953426752536898447418897867382445915582138619471976981 : Int) * 11187519171935048165328815022279814738855993822388304919683666136239270854827880655579498287344892061183141883740247773679138540184823100032779194013633103265792 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) + ((q11EdgeS004G037082P01LogUp - q11EdgeS004G037082P01LogDown) / q11EdgeS004G037082P01LogDown)) + ((q11EdgeS004G037082P01LogK : Rat) * L2.hi)) = N3.frac (5463653727272250912882878740210796901406349065031314642880663722603979976283963656883265652918601342061538900104323251223953426752536898447418897867382445915582138619471976981) (5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1126105577853 : Int) * 5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 ≤ (5463653722964033251938969199512219638190725400061518418506129838328093665777425289393670405334330737173350782602524063648622930180210678959480251842050711588157346144712271339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3602559302192937093577388709745904748147151753180035119651755647744293750605834968231410522350367459753471185079268819443988347480100463260976938274707095984867515106081112064 rfl
  have hInt115 : (5463653722964033251938969199512219638190725400061518418506129838328093665777425289393670405334330737173350782602524063648622930180210678959480251842050711588157346144712271339 : Int) * 1099511627776 < ((1126105577853 : Int)+1) * 5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1732065547095549465970424239568124344096039881183284715860246408491625655726124115125207542217623826134791508202023034307737106938474394466445391634442600015132484893918887935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) + ((q11EdgeS004G037082P01LogK : Rat) * L2.lo))) = N3.frac (1126105577853) 1099511627776 := root129_rdn_cert (1126105577853 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1126105578742 : Int)-1) * 5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 < (5463653727272250912882878740210796901406349065031314642880663722603979976283963656883265652918601342061538900104323251223953426752536898447418897867382445915582138619471976981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3391106331766111941908696564401654782160496975614699766441698040406832457308718362329673700253965140680578890918091595324574927853300691439915719685787180126906859996112224255 rfl
  have hInt119 : (5463653727272250912882878740210796901406349065031314642880663722603979976283963656883265652918601342061538900104323251223953426752536898447418897867382445915582138619471976981 : Int) * 1099511627776 ≤ (1126105578742 : Int) * 5334624849288486559547812949314029092243191634363319835512002056235919406331959083356618064567991285888262693281291853751725454418574857727422329909149696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1943518517522374617639116384912374310082694658748620069070304015829086949023240721026944364314026145207683802363200258427150526565274166287506610223362515873093140003887775744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) + ((q11EdgeS004G037082P01LogUp - q11EdgeS004G037082P01LogDown) / q11EdgeS004G037082P01LogDown)) + ((q11EdgeS004G037082P01LogK : Rat) * L2.hi))) = N3.frac (1126105578742) 1099511627776 := root129_rup_cert (1126105578742 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082P01LogPositive.lo = N3.frac (1126105577853) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G037082P01LogPositive.hi = N3.frac (563052789371) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1126105577853 : Int) * 1099511627776 = (1126105577853 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) + ((q11EdgeS004G037082P01LogK : Rat) * L2.lo))) = q11EdgeS004G037082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1126105578742 : Int) * 549755813888 = (563052789371 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082P01LogY * q11EdgeS004G037082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P01LogY) * q11EdgeS004G037082P01LogP6) / ((1 : Rat) - (q11EdgeS004G037082P01LogY ^ 2))))) + ((q11EdgeS004G037082P01LogUp - q11EdgeS004G037082P01LogDown) / q11EdgeS004G037082P01LogDown)) + ((q11EdgeS004G037082P01LogK : Rat) * L2.hi))) = q11EdgeS004G037082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082P01LogValue : QI := ⟨((1126105577853 : Rat) / 1099511627776), ((563052789371 : Rat) / 549755813888)⟩
theorem q11EdgeS004G037082P01LogValue_exact : logI q11EdgeS004G037082P01LogArgument = q11EdgeS004G037082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P01LogArgument q11EdgeS004G037082P01LogK q11EdgeS004G037082P01LogPositive q11EdgeS004G037082P01LogValue q11EdgeS004G037082P01LogK_exact q11EdgeS004G037082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P01LogArgument = N3.frac (33639449456304497453006332743280792132070929) (12079531542465702405874535531384236506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12079531542465702405874535531384236506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12079531542465702405874535531384236506249999 rfl
  have hInt7 : (0 : Int) * 12079531542465702405874535531384236506250000 < (33639449456304497453006332743280792132070929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33639449456304497453006332743280792132070928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P01LogPositive.lo = N3.frac (1126105577853) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082P01LogPositive.hi = N3.frac (563052789371) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G037082P01LogValue.lo = N3.frac (1126105577853) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082P01LogValue.hi = N3.frac (563052789371) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1126105577853 : Int) * 1099511627776 = (1126105577853 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082P01LogPositive.lo = q11EdgeS004G037082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (563052789371 : Int) * 549755813888 = (563052789371 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G037082P01LogPositive.hi = q11EdgeS004G037082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P01AtanMagnitude : Rat := ((4566134812921729702423 : Rat) / 3576291700425000000000)
def q11EdgeS004G037082P01AtanReduced : Rat := ((3576291700425000000000 : Rat) / 4566134812921729702423)
def q11EdgeS004G037082P01AtanRatio : Rat := ((606762362934810892731 : Rat) / 28993414352961918809692)
def q11EdgeS004G037082P01AtanDown : Rat := ((23010131377 : Rat) / 1099511627776)
def q11EdgeS004G037082P01AtanUp : Rat := ((11505065689 : Rat) / 549755813888)
def q11EdgeS004G037082P01AtanIndex : Nat := 3
theorem q11EdgeS004G037082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P01AtanArgument = q11EdgeS004G037082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P01AtanArgument = N3.frac (4566134812921729702423) (3576291700425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt5 : (0 : Int) * 3576291700425000000000 ≤ (4566134812921729702423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4566134812921729702423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P01AtanMagnitude = N3.frac (4566134812921729702423) (3576291700425000000000) := rfl
  have hInt8 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4566134812921729702423 : Int) * 3576291700425000000000 = (4566134812921729702423 : Int) * 3576291700425000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P01AtanArgument = q11EdgeS004G037082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P01AtanMagnitude = q11EdgeS004G037082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P01AtanMagnitude = N3.frac (4566134812921729702423) (3576291700425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt5 : (1 : Int) * 3576291700425000000000 < (4566134812921729702423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989843112496729702422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3576291700425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3576291700425000000000 * (4566134812921729702423 : Int) = (3576291700425000000000 : Int) * 1 * (4566134812921729702423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082P01AtanMagnitude) = N3.frac (3576291700425000000000) (4566134812921729702423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082P01AtanReduced = N3.frac (3576291700425000000000) (4566134812921729702423) := rfl
  have hInt14 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3576291700425000000000 : Int) * 4566134812921729702423 = (3576291700425000000000 : Int) * 4566134812921729702423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082P01AtanMagnitude) = q11EdgeS004G037082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082P01AtanIndex_exact : atIdx q11EdgeS004G037082P01AtanReduced = q11EdgeS004G037082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P01AtanReduced = N3.frac (3576291700425000000000) (4566134812921729702423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4566134812921729702423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4566134812921729702422 rfl
  have hInt12 : (1 : Int) * 4566134812921729702423 ≤ (3576291700425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24044198790478270297577 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4566134812921729702423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4566134812921729702422 rfl
  have hInt24 : (3 : Int) * 4566134812921729702423 ≤ (3576291700425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14911929164634810892731 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4566134812921729702423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4566134812921729702422 rfl
  have hInt36 : (5 : Int) * 4566134812921729702423 ≤ (3576291700425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5779659538791351487885 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G037082P01AtanIndex]
theorem q11EdgeS004G037082P01AtanRatio_exact : (q11EdgeS004G037082P01AtanReduced - (q11EdgeS004G037082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P01AtanReduced * ((q11EdgeS004G037082P01AtanIndex : Rat) / 4)) = q11EdgeS004G037082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P01AtanReduced = N3.frac (3576291700425000000000) (4566134812921729702423) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G037082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G037082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18264539251686918809692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3576291700425000000000 : Int) * 4 - (3 : Int) * 4566134812921729702423) * (18264539251686918809692 : Int) = (606762362934810892731 : Int) * 4566134812921729702423 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082P01AtanReduced - ((q11EdgeS004G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (606762362934810892731) (18264539251686918809692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3576291700425000000000 : Int) * (3 : Int) * (4566134812921729702423 : Int) = (2682218775318750000000 : Int) * 4566134812921729702423 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082P01AtanReduced * ((q11EdgeS004G037082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2682218775318750000000) (4566134812921729702423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4566134812921729702423 + (2682218775318750000000 : Int) * 1) * (4566134812921729702423 : Int) = (7248353588240479702423 : Int) * 1 * 4566134812921729702423 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P01AtanReduced * ((q11EdgeS004G037082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7248353588240479702423) (4566134812921729702423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18264539251686918809692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4566134812921729702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28993414352961918809692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7248353588240479702423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (606762362934810892731 : Int) * 4566134812921729702423 * (28993414352961918809692 : Int) = (606762362934810892731 : Int) * 18264539251686918809692 * (7248353588240479702423 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P01AtanReduced - ((q11EdgeS004G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P01AtanReduced * ((q11EdgeS004G037082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (606762362934810892731) (28993414352961918809692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P01AtanRatio = N3.frac (606762362934810892731) (28993414352961918809692) := rfl
  have hInt35 : (28993414352961918809692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28993414352961918809692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (606762362934810892731 : Int) * 28993414352961918809692 = (606762362934810892731 : Int) * 28993414352961918809692 := rfl
  have hBridge38 : ((q11EdgeS004G037082P01AtanReduced - ((q11EdgeS004G037082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P01AtanReduced * ((q11EdgeS004G037082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P01AtanDown_exact : rdn q11EdgeS004G037082P01AtanRatio = q11EdgeS004G037082P01AtanDown := by
  have hBridge1 : q11EdgeS004G037082P01AtanRatio = N3.frac (606762362934810892731) (28993414352961918809692) := rfl
  have hInt2 : 0 < (28993414352961918809692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23010131377 : Int) * 28993414352961918809692 ≤ (606762362934810892731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14214812352377155190372 rfl
  have hInt4 : (606762362934810892731 : Int) * 1099511627776 < ((23010131377 : Int)+1) * 28993414352961918809692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14778602000584763619319 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P01AtanRatio) = N3.frac (23010131377) 1099511627776 := root129_rdn_cert (23010131377 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23010131377 : Int) * 1099511627776 = (23010131377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P01AtanRatio) = q11EdgeS004G037082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P01AtanUp_exact : rup q11EdgeS004G037082P01AtanRatio = q11EdgeS004G037082P01AtanUp := by
  have hBridge1 : q11EdgeS004G037082P01AtanRatio = N3.frac (606762362934810892731) (28993414352961918809692) := rfl
  have hInt2 : 0 < (28993414352961918809692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23010131378 : Int)-1) * 28993414352961918809692 < (606762362934810892731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14214812352377155190371 rfl
  have hInt4 : (606762362934810892731 : Int) * 1099511627776 ≤ (23010131378 : Int) * 28993414352961918809692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14778602000584763619320 rfl
  have hBridge5 : (rup q11EdgeS004G037082P01AtanRatio) = N3.frac (23010131378) 1099511627776 := root129_rup_cert (23010131378 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P01AtanUp = N3.frac (11505065689) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23010131378 : Int) * 549755813888 = (11505065689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P01AtanRatio) = q11EdgeS004G037082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P01AtanH0 : Rat := ((8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G037082P01AtanH1 : Rat := ((2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G037082P01AtanH2 : Rat := ((1224042107581071696011336130758842253102229745233889066350646616670455309413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G037082P01AtanH3 : Rat := ((144639393189150435501035382753075049680321275388799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G037082P01AtanH4 : Rat := ((13293418820447039722522775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G037082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P01AtanP1 : Rat := ((529466145986799916129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G037082P01AtanP2 : Rat := ((280334399746115320932063979882201434344641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G037082P01AtanP3 : Rat := ((148427574221098619856877879910909401010545990390120238880614689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G037082P01AtanP4 : Rat := ((78587375681014781713052623389206889877193620786388420128066066332819924949165418881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G037082P01AtanP5 : Rat := ((41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G037082P01AtanP6 : Rat := ((22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G037082P01AtanH6_exact : hsum (-q11EdgeS004G037082P01AtanDown ^ 2) 6 0 = q11EdgeS004G037082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge8 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (-529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P01AtanH5_exact : hsum (-q11EdgeS004G037082P01AtanDown ^ 2) 5 1 = q11EdgeS004G037082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge8 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (-529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-529466145986799916129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH6)) = q11EdgeS004G037082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P01AtanDown ^ 2) 5 0 q11EdgeS004G037082P01AtanH6 q11EdgeS004G037082P01AtanH5 q11EdgeS004G037082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_325404f8f071c910 : q11EdgeS004G037082P01AtanH4 = N3.frac (13293418820447039722522775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanH4_exact : hsum (-q11EdgeS004G037082P01AtanDown ^ 2) 4 2 = q11EdgeS004G037082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge8 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (-529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P01AtanH4 = N3.frac (13293418820447039722522775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_325404f8f071c910
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-529466145986799916129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-529466145986799916129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH5) = N3.frac (-529466145986799916129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-529466145986799916129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293418820447039722522775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH5)) = N3.frac (13293418820447039722522775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293418820447039722522775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293418820447039722522775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH5)) = q11EdgeS004G037082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P01AtanDown ^ 2) 4 1 q11EdgeS004G037082P01AtanH5 q11EdgeS004G037082P01AtanH4 q11EdgeS004G037082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a70be563c898c79 : q11EdgeS004G037082P01AtanH3 = N3.frac (144639393189150435501035382753075049680321275388799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanH3_exact : hsum (-q11EdgeS004G037082P01AtanDown ^ 2) 3 3 = q11EdgeS004G037082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge8 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (-529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P01AtanH3 = N3.frac (144639393189150435501035382753075049680321275388799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a70be563c898c79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P01AtanH4 = N3.frac (13293418820447039722522775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_325404f8f071c910
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-529466145986799916129 : Int) * (13293418820447039722522775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7038415229850485875630812262424180802292337975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH4) = N3.frac (-7038415229850485875630812262424180802292337975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7038415229850485875630812262424180802292337975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144639393189150435501035382753075049680321275388799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH4)) = N3.frac (144639393189150435501035382753075049680321275388799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144639393189150435501035382753075049680321275388799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144639393189150435501035382753075049680321275388799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH4)) = q11EdgeS004G037082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P01AtanDown ^ 2) 3 2 q11EdgeS004G037082P01AtanH4 q11EdgeS004G037082P01AtanH3 q11EdgeS004G037082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5b9c4b1382214038 : q11EdgeS004G037082P01AtanH2 = N3.frac (1224042107581071696011336130758842253102229745233889066350646616670455309413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanH2_exact : hsum (-q11EdgeS004G037082P01AtanDown ^ 2) 2 4 = q11EdgeS004G037082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge8 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (-529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P01AtanH2 = N3.frac (1224042107581071696011336130758842253102229745233889066350646616670455309413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b9c4b1382214038
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P01AtanH3 = N3.frac (144639393189150435501035382753075049680321275388799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a70be563c898c79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-529466145986799916129 : Int) * (144639393189150435501035382753075049680321275388799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-76581662069728877977807451200055673243319060182974325525296165066039071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH3) = N3.frac (-76581662069728877977807451200055673243319060182974325525296165066039071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-76581662069728877977807451200055673243319060182974325525296165066039071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224042107581071696011336130758842253102229745233889066350646616670455309413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH3)) = N3.frac (1224042107581071696011336130758842253102229745233889066350646616670455309413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224042107581071696011336130758842253102229745233889066350646616670455309413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224042107581071696011336130758842253102229745233889066350646616670455309413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH3)) = q11EdgeS004G037082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P01AtanDown ^ 2) 2 3 q11EdgeS004G037082P01AtanH3 q11EdgeS004G037082P01AtanH2 q11EdgeS004G037082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ff912bc03dfd2d1d : q11EdgeS004G037082P01AtanH1 = N3.frac (2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanH1_exact : hsum (-q11EdgeS004G037082P01AtanDown ^ 2) 1 5 = q11EdgeS004G037082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge8 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (-529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P01AtanH1 = N3.frac (2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff912bc03dfd2d1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P01AtanH2 = N3.frac (1224042107581071696011336130758842253102229745233889066350646616670455309413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b9c4b1382214038
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-529466145986799916129 : Int) * (1224042107581071696011336130758842253102229745233889066350646616670455309413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-648088857226509954955099962144022410079204786599741069978016850549106905505006235445991144222277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH2) = N3.frac (-648088857226509954955099962144022410079204786599741069978016850549106905505006235445991144222277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-648088857226509954955099962144022410079204786599741069978016850549106905505006235445991144222277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH2)) = N3.frac (2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH2)) = q11EdgeS004G037082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P01AtanDown ^ 2) 1 4 q11EdgeS004G037082P01AtanH2 q11EdgeS004G037082P01AtanH1 q11EdgeS004G037082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2390ffd7f665ab40 : q11EdgeS004G037082P01AtanH0 = N3.frac (8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanH0_exact : hsum (-q11EdgeS004G037082P01AtanDown ^ 2) 0 6 = q11EdgeS004G037082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge8 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (-529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P01AtanH0 = N3.frac (8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2390ffd7f665ab40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P01AtanH1 = N3.frac (2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff912bc03dfd2d1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-529466145986799916129 : Int) * (2466416937631424635211294970663688669956044518535334208218855040184114676371134829041075219267523003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1305884270364275859657190462516481628806211705655676742519522477033454064066240634568765970374888907966405419173978215387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH1) = N3.frac (-1305884270364275859657190462516481628806211705655676742519522477033454064066240634568765970374888907966405419173978215387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1305884270364275859657190462516481628806211705655676742519522477033454064066240634568765970374888907966405419173978215387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH1)) = N3.frac (8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P01AtanDown ^ 2)) * q11EdgeS004G037082P01AtanH1)) = q11EdgeS004G037082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P01AtanDown ^ 2) 0 5 q11EdgeS004G037082P01AtanH1 q11EdgeS004G037082P01AtanH0 q11EdgeS004G037082P01AtanH1_exact hBridge33
theorem q11EdgeS004G037082P01AtanP0_exact : (q11EdgeS004G037082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_acf6eb815a723f37 : q11EdgeS004G037082P01AtanP1 = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanP1_exact : (q11EdgeS004G037082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P01AtanP1 = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acf6eb815a723f37
  have hBridge2 : q11EdgeS004G037082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge10 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (529466145986799916129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P01AtanP0 * (q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (529466145986799916129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (529466145986799916129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P01AtanP0 * (q11EdgeS004G037082P01AtanDown ^ 2)) = q11EdgeS004G037082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01AtanDown ^ 2) 0 q11EdgeS004G037082P01AtanP0 q11EdgeS004G037082P01AtanP1 q11EdgeS004G037082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e3af1662a5f9493c : q11EdgeS004G037082P01AtanP2 = N3.frac (280334399746115320932063979882201434344641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanP2_exact : (q11EdgeS004G037082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P01AtanP2 = N3.frac (280334399746115320932063979882201434344641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3af1662a5f9493c
  have hBridge2 : q11EdgeS004G037082P01AtanP1 = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acf6eb815a723f37
  have hBridge3 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge10 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (529466145986799916129 : Int) * (529466145986799916129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (280334399746115320932063979882201434344641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P01AtanP1 * (q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (280334399746115320932063979882201434344641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280334399746115320932063979882201434344641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (280334399746115320932063979882201434344641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P01AtanP1 * (q11EdgeS004G037082P01AtanDown ^ 2)) = q11EdgeS004G037082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01AtanDown ^ 2) 1 q11EdgeS004G037082P01AtanP1 q11EdgeS004G037082P01AtanP2 q11EdgeS004G037082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6458c4665e967816 : q11EdgeS004G037082P01AtanP3 = N3.frac (148427574221098619856877879910909401010545990390120238880614689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanP3_exact : (q11EdgeS004G037082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P01AtanP3 = N3.frac (148427574221098619856877879910909401010545990390120238880614689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6458c4665e967816
  have hBridge2 : q11EdgeS004G037082P01AtanP2 = N3.frac (280334399746115320932063979882201434344641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3af1662a5f9493c
  have hBridge3 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge10 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280334399746115320932063979882201434344641 : Int) * (529466145986799916129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (148427574221098619856877879910909401010545990390120238880614689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P01AtanP2 * (q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (148427574221098619856877879910909401010545990390120238880614689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148427574221098619856877879910909401010545990390120238880614689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (148427574221098619856877879910909401010545990390120238880614689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P01AtanP2 * (q11EdgeS004G037082P01AtanDown ^ 2)) = q11EdgeS004G037082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01AtanDown ^ 2) 2 q11EdgeS004G037082P01AtanP2 q11EdgeS004G037082P01AtanP3 q11EdgeS004G037082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_331b9c34602f67ee : q11EdgeS004G037082P01AtanP4 = N3.frac (78587375681014781713052623389206889877193620786388420128066066332819924949165418881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanP4_exact : (q11EdgeS004G037082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P01AtanP4 = N3.frac (78587375681014781713052623389206889877193620786388420128066066332819924949165418881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_331b9c34602f67ee
  have hBridge2 : q11EdgeS004G037082P01AtanP3 = N3.frac (148427574221098619856877879910909401010545990390120238880614689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6458c4665e967816
  have hBridge3 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge10 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148427574221098619856877879910909401010545990390120238880614689 : Int) * (529466145986799916129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (78587375681014781713052623389206889877193620786388420128066066332819924949165418881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P01AtanP3 * (q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (78587375681014781713052623389206889877193620786388420128066066332819924949165418881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78587375681014781713052623389206889877193620786388420128066066332819924949165418881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (78587375681014781713052623389206889877193620786388420128066066332819924949165418881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P01AtanP3 * (q11EdgeS004G037082P01AtanDown ^ 2)) = q11EdgeS004G037082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01AtanDown ^ 2) 3 q11EdgeS004G037082P01AtanP3 q11EdgeS004G037082P01AtanP4 q11EdgeS004G037082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5edb0d9b0fd924ce : q11EdgeS004G037082P01AtanP5 = N3.frac (41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanP5_exact : (q11EdgeS004G037082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P01AtanP5 = N3.frac (41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5edb0d9b0fd924ce
  have hBridge2 : q11EdgeS004G037082P01AtanP4 = N3.frac (78587375681014781713052623389206889877193620786388420128066066332819924949165418881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_331b9c34602f67ee
  have hBridge3 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge10 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78587375681014781713052623389206889877193620786388420128066066332819924949165418881 : Int) * (529466145986799916129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P01AtanP4 * (q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P01AtanP4 * (q11EdgeS004G037082P01AtanDown ^ 2)) = q11EdgeS004G037082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01AtanDown ^ 2) 4 q11EdgeS004G037082P01AtanP4 q11EdgeS004G037082P01AtanP5 q11EdgeS004G037082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5cc29244681b80fe : q11EdgeS004G037082P01AtanP6 = N3.frac (22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanP6_exact : (q11EdgeS004G037082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P01AtanP6 = N3.frac (22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5cc29244681b80fe
  have hBridge2 : q11EdgeS004G037082P01AtanP5 = N3.frac (41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5edb0d9b0fd924ce
  have hBridge3 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23010131377 : Int) * (23010131377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (529466145986799916129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P01AtanDown ^ 2) = (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanDown) := pow_two q11EdgeS004G037082P01AtanDown
  have hBridge10 : (q11EdgeS004G037082P01AtanDown ^ 2) = N3.frac (529466145986799916129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41609354925043661892450069540069778295750012471004549379749470453744862338221587842129793685317953031649 : Int) * (529466145986799916129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P01AtanP5 * (q11EdgeS004G037082P01AtanDown ^ 2)) = N3.frac (22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P01AtanP5 * (q11EdgeS004G037082P01AtanDown ^ 2)) = q11EdgeS004G037082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P01AtanDown ^ 2) 5 q11EdgeS004G037082P01AtanP5 q11EdgeS004G037082P01AtanP6 q11EdgeS004G037082P01AtanP5_exact hBridge19
def q11EdgeS004G037082P01AtanSeries : QI := ⟨((3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023 : Rat) / (45045 * 2 ^ 520)), ((3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G037082P01AtanShifted : QI := ⟨((9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P01AtanPositive : QI := ⟨((13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P01AtanValue : QI := ⟨((996565101517 : Rat) / 1099511627776), ((996565101519 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_44877e6c6629a13b : q11EdgeS004G037082P01AtanSeries.lo = N3.frac (3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b212f5c57ee95fc : q11EdgeS004G037082P01AtanSeries.hi = N3.frac (3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanSeries_exact : atser q11EdgeS004G037082P01AtanRatio = q11EdgeS004G037082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P01AtanRatio q11EdgeS004G037082P01AtanDown q11EdgeS004G037082P01AtanUp q11EdgeS004G037082P01AtanH0 q11EdgeS004G037082P01AtanP6 q11EdgeS004G037082P01AtanSeries
    q11EdgeS004G037082P01AtanDown_exact q11EdgeS004G037082P01AtanUp_exact q11EdgeS004G037082P01AtanH0_exact q11EdgeS004G037082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P01AtanDown = N3.frac (23010131377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P01AtanUp = N3.frac (11505065689) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P01AtanH0 = N3.frac (8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2390ffd7f665ab40
  have hBridge7 : q11EdgeS004G037082P01AtanP6 = N3.frac (22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5cc29244681b80fe
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23010131377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23010131377 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23010131377 : Int) * (8946189943300773987298102740527919662923624360447603795215715147936310556224288498757152383145302697017438085466396086332453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (205853005918946990473513473322391173780374152450896965852757409609023496327392823434752177554582055538803676406545128265228377628677781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanH0) = N3.frac (205853005918946990473513473322391173780374152450896965852757409609023496327392823434752177554582055538803676406545128265228377628677781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23010131377 : Int) * (22030744789159739569093821561495430585716503813778439901096086559249909490561463999873044165841526192362088893434194482566721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (506930331931723772923954202969005142362520812432163444894319838028904311953178428130534657576936893448438239392073367748028786378104817 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanP6) = N3.frac (506930331931723772923954202969005142362520812432163444894319838028904311953178428130534657576936893448438239392073367748028786378104817) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (506930331931723772923954202969005142362520812432163444894319838028904311953178428130534657576936893448438239392073367748028786378104817 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (506930331931723772923954202969005142362520812432163444894319838028904311953178428130534657576936893448438239392073367748028786378104817 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanP6) / (13 : Rat)) = N3.frac (506930331931723772923954202969005142362520812432163444894319838028904311953178428130534657576936893448438239392073367748028786378104817) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((205853005918946990473513473322391173780374152450896965852757409609023496327392823434752177554582055538803676406545128265228377628677781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (506930331931723772923954202969005142362520812432163444894319838028904311953178428130534657576936893448438239392073367748028786378104817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanH0) - ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanP6) / (13 : Rat))) = N3.frac (3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((205853005918946990473513473322391173780374152450896965852757409609023496327392823434752177554582055538803676406545128265228377628677781 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (506930331931723772923954202969005142362520812432163444894319838028904311953178428130534657576936893448438239392073367748028786378104817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3235193180709075315790587045830043577381983684200648254760230214384435452107775696681982749887995503757982284550100547257463781710618050986409061375196843971833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanH0) + ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanP6) / (13 : Rat))) = N3.frac (3235193180709075315790587045830043577381983684200648254760230214384435452107775696681982749887995503757982284550100547257463781710618050986409061375196843971833) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11505065689 : Int) * 1099511627776 - (23010131377 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G037082P01AtanUp - q11EdgeS004G037082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3235193180709075315790587045830043577381983684200648254760230214384435452107775696681982749887995503757982284550100547257463781710618050986409061375196843971833 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanH0) + ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P01AtanUp - q11EdgeS004G037082P01AtanDown)) = N3.frac (3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082P01AtanSeries.lo = N3.frac (3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44877e6c6629a13b
  have hBridge52 : q11EdgeS004G037082P01AtanSeries.hi = N3.frac (3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b212f5c57ee95fc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanH0) - ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanP6) / (13 : Rat))) = q11EdgeS004G037082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanH0) + ((q11EdgeS004G037082P01AtanDown * q11EdgeS004G037082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P01AtanUp - q11EdgeS004G037082P01AtanDown)) = q11EdgeS004G037082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dfd1a5d634ccb7e0 : q11EdgeS004G037082P01AtanShifted.lo = N3.frac (9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3aa05d0a5b293cde : q11EdgeS004G037082P01AtanShifted.hi = N3.frac (9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanShifted_exact : atanS q11EdgeS004G037082P01AtanReduced = q11EdgeS004G037082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P01AtanReduced q11EdgeS004G037082P01AtanRatio q11EdgeS004G037082P01AtanIndex q11EdgeS004G037082P01AtanSeries q11EdgeS004G037082P01AtanShifted
    q11EdgeS004G037082P01AtanIndex_exact q11EdgeS004G037082P01AtanRatio_exact q11EdgeS004G037082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P01AtanSeries.lo = N3.frac (3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44877e6c6629a13b
  have hBridge9 : q11EdgeS004G037082P01AtanSeries.hi = N3.frac (3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b212f5c57ee95fc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3235193180709075315787074018629756731635620681574073049123657945154280559434658060204442443006159977251037679373092374585866104711630982547915221885596577590023 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G037082P01AtanSeries.lo) = N3.frac (9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3235193180849694479239570915892627624598016860443093858096573839874886177354100566657119092246314692170477280390994951369827543038943505050882602186818684949753 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G037082P01AtanSeries.hi) = N3.frac (9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P01AtanShifted.lo = N3.frac (9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfd1a5d634ccb7e0
  have hBridge21 : q11EdgeS004G037082P01AtanShifted.hi = N3.frac (9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aa05d0a5b293cde
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G037082P01AtanSeries.lo) = q11EdgeS004G037082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G037082P01AtanSeries.hi) = q11EdgeS004G037082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ab6ea9c45bf10d5c : q11EdgeS004G037082P01AtanPositive.lo = N3.frac (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_162a8ebd1c86f38a : q11EdgeS004G037082P01AtanPositive.hi = N3.frac (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P01AtanPositive_exact : atanP q11EdgeS004G037082P01AtanMagnitude = q11EdgeS004G037082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P01AtanMagnitude q11EdgeS004G037082P01AtanReduced q11EdgeS004G037082P01AtanShifted q11EdgeS004G037082P01AtanPositive
    q11EdgeS004G037082P01AtanReduced_exact q11EdgeS004G037082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P01AtanMagnitude = N3.frac (4566134812921729702423) (3576291700425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt7 : (1 : Int) * 3576291700425000000000 < (4566134812921729702423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 989843112496729702422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082P01AtanShifted.lo = N3.frac (9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfd1a5d634ccb7e0
  have hBridge24 : q11EdgeS004G037082P01AtanShifted.hi = N3.frac (9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aa05d0a5b293cde
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9796948187330632763803446811949312293374177321880005639090325762052277862888881580066506780620048250641767226859714958626544812268307640732904856704994849410545101994519013801 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082P01AtanShifted.hi) = N3.frac (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9796948187317222275330783952741857368765176539903655666583910704749032011944121323326682195126175758485417095774824575192398160571089017559371563908292872112762328161035638359 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082P01AtanShifted.lo) = N3.frac (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082P01AtanPositive.lo = N3.frac (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab6ea9c45bf10d5c
  have hBridge46 : q11EdgeS004G037082P01AtanPositive.hi = N3.frac (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_162a8ebd1c86f38a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082P01AtanShifted.hi) = q11EdgeS004G037082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082P01AtanShifted.lo) = q11EdgeS004G037082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082P01AtanValue_exact : atanI q11EdgeS004G037082P01AtanArgument = q11EdgeS004G037082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P01AtanArgument q11EdgeS004G037082P01AtanMagnitude q11EdgeS004G037082P01AtanPositive q11EdgeS004G037082P01AtanValue
    q11EdgeS004G037082P01AtanMagnitude_exact q11EdgeS004G037082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P01AtanArgument = N3.frac (4566134812921729702423) (3576291700425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3576291700425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3576291700424999999999 rfl
  have hInt7 : (0 : Int) * 3576291700425000000000 ≤ (4566134812921729702423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4566134812921729702423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P01AtanPositive.lo = N3.frac (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab6ea9c45bf10d5c
  have hBridge10 : q11EdgeS004G037082P01AtanPositive.hi = N3.frac (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_162a8ebd1c86f38a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (996565101517 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6884757040174666273986826812092635949799965825723240582306862115269797019607375272945180857083590233943887648444820512447285454455752909834345674674643742543018649228970819584 rfl
  have hInt13 : (13364424791129864166169521815916086163555255492051920918797456564620339291295820072542099167079839100844909599138138135783684403191424454674198915273620094732939817737626998359 : Int) * 1099511627776 < ((996565101517 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7860230953093504779487586177267284431359898270677744761920623852319237666297481259526509273798445041942281420207773827413733677655187843174372677851700449456981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P01AtanPositive.lo) = N3.frac (996565101517) 1099511627776 := root129_rdn_cert (996565101517 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((996565101519 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6884757137816748375038799679202808531799563468017724173411472463481793587098813190084579898228354964416426372126871049490007267947924378844530116987790510377612876039151681535 rfl
  have hInt17 : (13364424791143274654715909615089881943431628338975070493209670942405590068961717759119868926003235875663618180877438695597261900231906049547037303730876775795766183333742094761 : Int) * 1099511627776 ≤ (996565101519 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7860230855451422678435613310157111849360300628383261170816013504107241098806043342387110232653680311469742696525723290371011864163016374164188235538553681622387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G037082P01AtanPositive.hi) = N3.frac (996565101519) 1099511627776 := root129_rup_cert (996565101519 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P01AtanValue.lo = N3.frac (996565101517) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G037082P01AtanValue.hi = N3.frac (996565101519) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996565101517 : Int) * 1099511627776 = (996565101517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P01AtanPositive.lo) = q11EdgeS004G037082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (996565101519 : Int) * 1099511627776 = (996565101519 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P01AtanPositive.hi) = q11EdgeS004G037082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P01 : EV := ⟨⟨((80164309157 : Rat) / 274877906944), ((320657237215 : Rat) / 1099511627776)⟩, ⟨((1126105577853 : Rat) / 2199023255552), ((563052789371 : Rat) / 1099511627776)⟩, ⟨((996565101517 : Rat) / 1099511627776), ((996565101519 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G037082P01AtU_exact : edge q11EdgeS004G037082P01U q11EdgeS004G037082Y = q11EdgeS004G037082P01 := by
  refine q11Edge082_exact q11EdgeS004G037082P01U q11EdgeS004G037082Y q11EdgeS004G037082P01LogArgument q11EdgeS004G037082P01AtanArgument q11EdgeS004G037082P01LogValue q11EdgeS004G037082P01AtanValue q11EdgeS004G037082P01
    q11EdgeS004G037082P01LogArgument_exact q11EdgeS004G037082P01AtanArgument_exact q11EdgeS004G037082P01LogValue_exact q11EdgeS004G037082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P01U = N3.frac (4566134812921729702423) (3475562046988328822500) := rfl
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
  have hInt18 : (0 : Int) * 3475562046988328822500 ≤ (4566134812921729702423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4566134812921729702423 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P01LogValue.lo = N3.frac (1126105577853) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082P01LogValue.hi = N3.frac (563052789371) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1126105577853 : Int) * (2199023255552 : Int) = (1126105577853 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.lo) = N3.frac (1126105577853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (563052789371 : Int) * (1099511627776 : Int) = (563052789371 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.hi) = N3.frac (563052789371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P01AtanValue.lo = N3.frac (996565101517) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G037082P01AtanValue.hi = N3.frac (996565101519) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1126105577853 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1072917677699 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1072917677699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4566134812921729702423 : Int) * (-1072917677699 : Int) * (7642841767441248044201824747520000 : Int) = (-4899086759540540049377875493364677 : Int) * 3475562046988328822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.lo) - (1 : Rat))) = N3.frac (-4899086759540540049377875493364677) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (996565101517 : Int) * (11941940261626950069065351168 : Int) = (11137523442151389615764765625 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P01AtanValue.lo) = N3.frac (11137523442151389615764765625) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4899086759540540049377875493364677 : Int) * 11941940261626950069065351168 + (11137523442151389615764765625 : Int) * 7642841767441248044201824747520000) * (7642841767441248044201824747520000 : Int) = (2228928243436349304711574506635323 : Int) * 7642841767441248044201824747520000 * 11941940261626950069065351168 := rfl
  have hBridge57 : ((q11EdgeS004G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P01AtanValue.lo)) = N3.frac (2228928243436349304711574506635323) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((563052789371 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-536458838405 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.hi) - (1 : Rat)) = N3.frac (-536458838405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3475562046988328822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (764284176744124804420182474752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4566134812921729702423 : Int) * (-536458838405 : Int) * (764284176744124804420182474752000 : Int) = (-489908675548124620069045778791063 : Int) * 3475562046988328822500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.hi) - (1 : Rat))) = N3.frac (-489908675548124620069045778791063) (764284176744124804420182474752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (996565101519 : Int) * (11941940261626950069065351168 : Int) = (11137523442173741438892421875 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P01AtanValue.hi) = N3.frac (11137523442173741438892421875) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (764284176744124804420182474752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (764284176744124804420182474752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-489908675548124620069045778791063 : Int) * 11941940261626950069065351168 + (11137523442173741438892421875 : Int) * 764284176744124804420182474752000) * (764284176744124804420182474752000 : Int) = (222892824750994832020069221208937 : Int) * 764284176744124804420182474752000 * 11941940261626950069065351168 := rfl
  have hBridge77 : ((q11EdgeS004G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P01AtanValue.hi)) = N3.frac (222892824750994832020069221208937) (764284176744124804420182474752000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7642841767441248044201824747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (320657236628 : Int) * 7642841767441248044201824747520000 ≤ (2228928243436349304711574506635323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3830791673082390523601108386971648 rfl
  have hInt80 : (2228928243436349304711574506635323 : Int) * 1099511627776 < ((320657236628 : Int)+1) * 7642841767441248044201824747520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3812050094358857520600716360548351 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P01AtanValue.lo))) = N3.frac (320657236628) 1099511627776 := root129_rdn_cert (320657236628 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (764284176744124804420182474752000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((320657237215 : Int)-1) * 764284176744124804420182474752000 < (222892824750994832020069221208937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409500037966188175917313647706111 rfl
  have hInt84 : (222892824750994832020069221208937 : Int) * 1099511627776 ≤ (320657237215 : Int) * 764284176744124804420182474752000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354784138777936628502868827045888 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P01AtanValue.hi))) = N3.frac (320657237215) 1099511627776 := root129_rup_cert (320657237215 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P01.g.lo = N3.frac (80164309157) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (320657236628 : Int) * 274877906944 = (80164309157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P01AtanValue.lo))) = q11EdgeS004G037082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P01.g.hi = N3.frac (320657237215) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (320657237215 : Int) * 1099511627776 = (320657237215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P01AtanValue.hi))) = q11EdgeS004G037082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P01.l.lo = N3.frac (1126105577853) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1126105577853 : Int) * 2199023255552 = (1126105577853 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.lo) = q11EdgeS004G037082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P01.l.hi = N3.frac (563052789371) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (563052789371 : Int) * 1099511627776 = (563052789371 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P01LogValue.hi) = q11EdgeS004G037082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P01.a.lo = N3.frac (996565101517) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (996565101517 : Int) * 1099511627776 = (996565101517 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G037082P01AtanValue.lo = q11EdgeS004G037082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P01.a.hi = N3.frac (996565101519) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (996565101519 : Int) * 1099511627776 = (996565101519 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G037082P01AtanValue.hi = q11EdgeS004G037082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P01_exact : edge (q11EdgeS004G037082X - pinnedEdge 1) q11EdgeS004G037082Y = q11EdgeS004G037082P01 := by
  rw [q11EdgeS004G037082P01U_exact]
  exact q11EdgeS004G037082P01AtU_exact

end Li2Lean.P0.Q11Data
end
