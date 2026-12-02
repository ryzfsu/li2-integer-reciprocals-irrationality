/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082P05U : Rat := ((955554286819529403277 : Rat) / 626532104155745802500)
def q11EdgeS001G024082P05LogArgument : Rat := ((918105562186146066086754283279555698338729 : Rat) / 392542477537826306683243674996369006250000)
def q11EdgeS001G024082P05AtanArgument : Rat := ((30824331832888045267 : Rat) / 2285903762500000000)
theorem q11EdgeS001G024082P05U_exact : q11EdgeS001G024082X - pinnedEdge 5 = q11EdgeS001G024082P05U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 32 - (28 : Int) * 1253064208311491605000) * (626532104155745802500 : Int) = (955554286819529403277 : Int) * 1253064208311491605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G024082X - pinnedEdge 5) = N3.frac (955554286819529403277) (626532104155745802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082P05U = N3.frac (955554286819529403277) (626532104155745802500) := rfl
  have hInt9 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (955554286819529403277 : Int) * 626532104155745802500 = (955554286819529403277 : Int) * 626532104155745802500 := rfl
  have hBridge12 : (q11EdgeS001G024082X - pinnedEdge 5) = q11EdgeS001G024082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082P05LogArgument_exact : q11EdgeS001G024082P05U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082P05LogArgument := by
  have hBridge1 : q11EdgeS001G024082P05U = N3.frac (955554286819529403277) (626532104155745802500) := rfl
  have hInt2 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955554286819529403277 : Int) * (955554286819529403277 : Int) * (392542477537826306683243674996369006250000 : Int) = (913083995059179464280348033279555698338729 : Int) * 626532104155745802500 * 626532104155745802500 := rfl
  have hBridge6 : (q11EdgeS001G024082P05U * q11EdgeS001G024082P05U) = N3.frac (913083995059179464280348033279555698338729) (392542477537826306683243674996369006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05U ^ 2) = (q11EdgeS001G024082P05U * q11EdgeS001G024082P05U) := pow_two q11EdgeS001G024082P05U
  have hBridge8 : (q11EdgeS001G024082P05U ^ 2) = N3.frac (913083995059179464280348033279555698338729) (392542477537826306683243674996369006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((913083995059179464280348033279555698338729 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 392542477537826306683243674996369006250000) * (392542477537826306683243674996369006250000 : Int) = (918105562186146066086754283279555698338729 : Int) * 392542477537826306683243674996369006250000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082P05U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (918105562186146066086754283279555698338729) (392542477537826306683243674996369006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082P05LogArgument = N3.frac (918105562186146066086754283279555698338729) (392542477537826306683243674996369006250000) := rfl
  have hInt23 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (918105562186146066086754283279555698338729 : Int) * 392542477537826306683243674996369006250000 = (918105562186146066086754283279555698338729 : Int) * 392542477537826306683243674996369006250000 := rfl
  have hBridge26 : ((q11EdgeS001G024082P05U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082P05AtanArgument_exact : q11EdgeS001G024082P05U / q11EdgeS001G024082Y = q11EdgeS001G024082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G024082P05U = N3.frac (955554286819529403277) (626532104155745802500) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2285903762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (955554286819529403277 : Int) * 250612841662298321 * (2285903762500000000 : Int) = (30824331832888045267 : Int) * 626532104155745802500 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082P05U / q11EdgeS001G024082Y) = N3.frac (30824331832888045267) (2285903762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082P05AtanArgument = N3.frac (30824331832888045267) (2285903762500000000) := rfl
  have hInt10 : (2285903762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2285903762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30824331832888045267 : Int) * 2285903762500000000 = (30824331832888045267 : Int) * 2285903762500000000 := rfl
  have hBridge13 : (q11EdgeS001G024082P05U / q11EdgeS001G024082Y) = q11EdgeS001G024082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082P05LogK : Int := 1
def q11EdgeS001G024082P05LogDown : Rat := ((1285807013143 : Rat) / 1099511627776)
def q11EdgeS001G024082P05LogUp : Rat := ((160725876643 : Rat) / 137438953472)
def q11EdgeS001G024082P05LogY : Rat := ((186295385367 : Rat) / 2385318640919)
theorem q11EdgeS001G024082P05LogK_exact : logRed q11EdgeS001G024082P05LogArgument = q11EdgeS001G024082P05LogK := by
  have hBridge1 : q11EdgeS001G024082P05LogArgument = N3.frac (918105562186146066086754283279555698338729) (392542477537826306683243674996369006250000) := rfl
  have hInt2 : (392542477537826306683243674996369006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-162300430320053273700199863740578616928631 : Int) * 918105562186146066086754283279555698338729 + (379599499031762977247592227487991277363529 : Int) * 392542477537826306683243674996369006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082P05LogArgument.num = (918105562186146066086754283279555698338729 : Int) ∧ q11EdgeS001G024082P05LogArgument.den = (392542477537826306683243674996369006250000 : Nat) := N3.canonical hInt2 (-162300430320053273700199863740578616928631) (379599499031762977247592227487991277363529) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 918105562186146066086754283279555698338729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (918105562186146066086754283279555698338729 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 918105562186146066086754283279555698338729 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392542477537826306683243674996369006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392542477537826306683243674996369006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392542477537826306683243674996369006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (785084955075652613366487349992738012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (918105562186146066086754283279555698338729 : Int) * 1 * (785084955075652613366487349992738012500000 : Int) = (918105562186146066086754283279555698338729 : Int) * 392542477537826306683243674996369006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082P05LogArgument / pow2z (1 : Int)) = N3.frac (918105562186146066086754283279555698338729) (785084955075652613366487349992738012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (785084955075652613366487349992738012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785084955075652613366487349992738012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (918105562186146066086754283279555698338729 : Int) * 3 ≤ (4 : Int) * 785084955075652613366487349992738012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386023133744172255205686550132284954983813 rfl
  have hBridge42 : (q11EdgeS001G024082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (785084955075652613366487349992738012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785084955075652613366487349992738012499999 rfl
  have hInt45 : (2 : Int) * 785084955075652613366487349992738012500000 ≤ (918105562186146066086754283279555698338729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184146776407132971527288149853191070016187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G024082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G024082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 918105562186146066086754283279555698338729 : Int) - (Nat.log2 392542477537826306683243674996369006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G024082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G024082P05LogDown_exact : rdn (q11EdgeS001G024082P05LogArgument / pow2z q11EdgeS001G024082P05LogK) = q11EdgeS001G024082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogArgument = N3.frac (918105562186146066086754283279555698338729) (392542477537826306683243674996369006250000) := rfl
  have hInt10 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785084955075652613366487349992738012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918105562186146066086754283279555698338729 : Int) * 1 * (785084955075652613366487349992738012500000 : Int) = (918105562186146066086754283279555698338729 : Int) * 392542477537826306683243674996369006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P05LogArgument / pow2z q11EdgeS001G024082P05LogK) = N3.frac (918105562186146066086754283279555698338729) (785084955075652613366487349992738012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785084955075652613366487349992738012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285807013143 : Int) * 785084955075652613366487349992738012500000 ≤ (918105562186146066086754283279555698338729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157829844920774933388778949329143525436704 rfl
  have hInt18 : (918105562186146066086754283279555698338729 : Int) * 1099511627776 < ((1285807013143 : Int)+1) * 785084955075652613366487349992738012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627255110154877679977708400663594487063295 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082P05LogArgument / pow2z q11EdgeS001G024082P05LogK)) = N3.frac (1285807013143) 1099511627776 := root129_rdn_cert (1285807013143 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P05LogDown = N3.frac (1285807013143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285807013143 : Int) * 1099511627776 = (1285807013143 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082P05LogArgument / pow2z q11EdgeS001G024082P05LogK)) = q11EdgeS001G024082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P05LogUp_exact : rup (q11EdgeS001G024082P05LogArgument / pow2z q11EdgeS001G024082P05LogK) = q11EdgeS001G024082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogArgument = N3.frac (918105562186146066086754283279555698338729) (392542477537826306683243674996369006250000) := rfl
  have hInt10 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785084955075652613366487349992738012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918105562186146066086754283279555698338729 : Int) * 1 * (785084955075652613366487349992738012500000 : Int) = (918105562186146066086754283279555698338729 : Int) * 392542477537826306683243674996369006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P05LogArgument / pow2z q11EdgeS001G024082P05LogK) = N3.frac (918105562186146066086754283279555698338729) (785084955075652613366487349992738012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785084955075652613366487349992738012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285807013144 : Int)-1) * 785084955075652613366487349992738012500000 < (918105562186146066086754283279555698338729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157829844920774933388778949329143525436703 rfl
  have hInt18 : (918105562186146066086754283279555698338729 : Int) * 1099511627776 ≤ (1285807013144 : Int) * 785084955075652613366487349992738012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 627255110154877679977708400663594487063296 rfl
  have hBridge19 : (rup (q11EdgeS001G024082P05LogArgument / pow2z q11EdgeS001G024082P05LogK)) = N3.frac (1285807013144) 1099511627776 := root129_rup_cert (1285807013144 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P05LogUp = N3.frac (160725876643) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285807013144 : Int) * 137438953472 = (160725876643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082P05LogArgument / pow2z q11EdgeS001G024082P05LogK)) = q11EdgeS001G024082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P05LogY_exact : logCoordinate q11EdgeS001G024082P05LogDown = q11EdgeS001G024082P05LogY := by
  have hBridge1 : q11EdgeS001G024082P05LogDown = N3.frac (1285807013143) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1285807013143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186295385367 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082P05LogDown - (1 : Rat)) = N3.frac (186295385367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1285807013143 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385318640919 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082P05LogDown + (1 : Rat)) = N3.frac (2385318640919) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186295385367 : Int) * 1099511627776 * (2385318640919 : Int) = (186295385367 : Int) * 1099511627776 * (2385318640919 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082P05LogDown - (1 : Rat)) / (q11EdgeS001G024082P05LogDown + (1 : Rat))) = N3.frac (186295385367) (2385318640919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082P05LogDown = ((q11EdgeS001G024082P05LogDown - (1 : Rat)) / (q11EdgeS001G024082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082P05LogDown = N3.frac (186295385367) (2385318640919) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt23 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186295385367 : Int) * 2385318640919 = (186295385367 : Int) * 2385318640919 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082P05LogDown = q11EdgeS001G024082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082P05LogH0 : Rat := ((328633688785406478366406630956554141879653263340258140284870726476931429968645461400389438704311827192959575863054904184639956 : Rat) / 327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055)
def q11EdgeS001G024082P05LogH1 : Rat := ((57853200311959939719271820259041739750727262712809109136112173242238801015737693778784445053880979927 : Rat) / 172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765)
def q11EdgeS001G024082P05LogH2 : Rat := ((2035017616747196692713112624714262851830671328974489552299011427019475590816 : Rat) / 10130738431611489751059529632703682948509156043210197999612580099779165976455)
def q11EdgeS001G024082P05LogH3 : Rat := ((357803063188903989779660339785084468209454022030615 : Rat) / 2492736275105978904544514004482599018335460018849517)
def q11EdgeS001G024082P05LogH4 : Rat := ((62899548941353669212332372 : Rat) / 563284756852850860855291539)
def q11EdgeS001G024082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P05LogP1 : Rat := ((34705970609039037724689 : Rat) / 5689745018715665261164561)
def q11EdgeS001G024082P05LogP2 : Rat := ((1204504395915481515132398859275150894160146721 : Rat) / 32373198377999726033045636421851935303057922322721)
def q11EdgeS001G024082P05LogP3 : Rat := ((41803494163101022223262262377169121150814642832858879074570244094769 : Rat) / 184195244211117995473809629685521508154711928058367236356592365450530290481)
def q11EdgeS001G024082P05LogP4 : Rat := ((1450830839779719042874573270328924174172656461394710345481699022823110940934284120247051841 : Rat) / 1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841)
def q11EdgeS001G024082P05LogP5 : Rat := ((50352492484082354271176182134854162329911270955003669245647785892910723163552528610208299336572850149432868602449 : Rat) / 5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801)
def q11EdgeS001G024082P05LogP6 : Rat := ((1747532124244421234409964741693920571369610088402393497311948773712280794152339424821235512874046643458022428008079512255430916253163361 : Rat) / 33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361)
theorem q11EdgeS001G024082P05LogH6_exact : hsum (q11EdgeS001G024082P05LogY ^ 2) 6 0 = q11EdgeS001G024082P05LogH6 := by
  have hBridge1 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt2 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge6 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge8 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082P05LogH5_exact : hsum (q11EdgeS001G024082P05LogY ^ 2) 5 1 = q11EdgeS001G024082P05LogH5 := by
  have hBridge1 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt2 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge6 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge8 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34705970609039037724689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5689745018715665261164561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH6)) = q11EdgeS001G024082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 5 0 q11EdgeS001G024082P05LogH6 q11EdgeS001G024082P05LogH5 q11EdgeS001G024082P05LogH6_exact hBridge32
theorem q11EdgeS001G024082P05LogH4_exact : hsum (q11EdgeS001G024082P05LogY ^ 2) 4 2 = q11EdgeS001G024082P05LogH4 := by
  have hBridge1 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt2 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge6 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge8 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogH4 = N3.frac (62899548941353669212332372) (563284756852850860855291539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62587195205872317872810171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34705970609039037724689 : Int) * (1 : Int) * (62587195205872317872810171 : Int) = (34705970609039037724689 : Int) * 5689745018715665261164561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH5) = N3.frac (34705970609039037724689) (62587195205872317872810171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62587195205872317872810171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563284756852850860855291539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62587195205872317872810171 + (34705970609039037724689 : Int) * 9) * (563284756852850860855291539 : Int) = (62899548941353669212332372 : Int) * 9 * 62587195205872317872810171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH5)) = N3.frac (62899548941353669212332372) (563284756852850860855291539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563284756852850860855291539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563284756852850860855291539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62899548941353669212332372 : Int) * 563284756852850860855291539 = (62899548941353669212332372 : Int) * 563284756852850860855291539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH5)) = q11EdgeS001G024082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 4 1 q11EdgeS001G024082P05LogH5 q11EdgeS001G024082P05LogH4 q11EdgeS001G024082P05LogH5_exact hBridge32
theorem q11EdgeS001G024082P05LogH3_exact : hsum (q11EdgeS001G024082P05LogY ^ 2) 3 3 = q11EdgeS001G024082P05LogH3 := by
  have hBridge1 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt2 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge6 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge8 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogH3 = N3.frac (357803063188903989779660339785084468209454022030615) (2492736275105978904544514004482599018335460018849517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P05LogH4 = N3.frac (62899548941353669212332372) (563284756852850860855291539) := rfl
  have hInt19 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563284756852850860855291539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356105182157996986363502000640371288333637145549931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34705970609039037724689 : Int) * (62899548941353669212332372 : Int) * (356105182157996986363502000640371288333637145549931 : Int) = (242554432986714773736905592101882839402410925812 : Int) * 5689745018715665261164561 * 563284756852850860855291539 := rfl
  have hBridge23 : ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH4) = N3.frac (242554432986714773736905592101882839402410925812) (356105182157996986363502000640371288333637145549931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356105182157996986363502000640371288333637145549931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2492736275105978904544514004482599018335460018849517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 356105182157996986363502000640371288333637145549931 + (242554432986714773736905592101882839402410925812 : Int) * 7) * (2492736275105978904544514004482599018335460018849517 : Int) = (357803063188903989779660339785084468209454022030615 : Int) * 7 * 356105182157996986363502000640371288333637145549931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH4)) = N3.frac (357803063188903989779660339785084468209454022030615) (2492736275105978904544514004482599018335460018849517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2492736275105978904544514004482599018335460018849517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2492736275105978904544514004482599018335460018849517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (357803063188903989779660339785084468209454022030615 : Int) * 2492736275105978904544514004482599018335460018849517 = (357803063188903989779660339785084468209454022030615 : Int) * 2492736275105978904544514004482599018335460018849517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH4)) = q11EdgeS001G024082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 3 2 q11EdgeS001G024082P05LogH4 q11EdgeS001G024082P05LogH3 q11EdgeS001G024082P05LogH4_exact hBridge32
theorem q11EdgeS001G024082P05LogH2_exact : hsum (q11EdgeS001G024082P05LogY ^ 2) 2 4 = q11EdgeS001G024082P05LogH2 := by
  have hBridge1 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt2 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge6 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge8 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogH2 = N3.frac (2035017616747196692713112624714262851830671328974489552299011427019475590816) (10130738431611489751059529632703682948509156043210197999612580099779165976455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P05LogH3 = N3.frac (357803063188903989779660339785084468209454022030615) (2492736275105978904544514004482599018335460018849517) := rfl
  have hInt19 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2492736275105978904544514004482599018335460018849517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2026147686322297950211905926540736589701831208642039599922516019955833195291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34705970609039037724689 : Int) * (357803063188903989779660339785084468209454022030615 : Int) * (2026147686322297950211905926540736589701831208642039599922516019955833195291 : Int) = (1773986084979748500241339634705252425768024066489990475299081412728479105 : Int) * 5689745018715665261164561 * 2492736275105978904544514004482599018335460018849517 := rfl
  have hBridge23 : ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH3) = N3.frac (1773986084979748500241339634705252425768024066489990475299081412728479105) (2026147686322297950211905926540736589701831208642039599922516019955833195291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2026147686322297950211905926540736589701831208642039599922516019955833195291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10130738431611489751059529632703682948509156043210197999612580099779165976455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2026147686322297950211905926540736589701831208642039599922516019955833195291 + (1773986084979748500241339634705252425768024066489990475299081412728479105 : Int) * 5) * (10130738431611489751059529632703682948509156043210197999612580099779165976455 : Int) = (2035017616747196692713112624714262851830671328974489552299011427019475590816 : Int) * 5 * 2026147686322297950211905926540736589701831208642039599922516019955833195291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH3)) = N3.frac (2035017616747196692713112624714262851830671328974489552299011427019475590816) (10130738431611489751059529632703682948509156043210197999612580099779165976455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10130738431611489751059529632703682948509156043210197999612580099779165976455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10130738431611489751059529632703682948509156043210197999612580099779165976455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2035017616747196692713112624714262851830671328974489552299011427019475590816 : Int) * 10130738431611489751059529632703682948509156043210197999612580099779165976455 = (2035017616747196692713112624714262851830671328974489552299011427019475590816 : Int) * 10130738431611489751059529632703682948509156043210197999612580099779165976455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH3)) = q11EdgeS001G024082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 2 3 q11EdgeS001G024082P05LogH3 q11EdgeS001G024082P05LogH2 q11EdgeS001G024082P05LogH3_exact hBridge32
theorem q11EdgeS001G024082P05LogH1_exact : hsum (q11EdgeS001G024082P05LogY ^ 2) 1 5 = q11EdgeS001G024082P05LogH1 := by
  have hBridge1 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt2 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge6 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge8 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogH1 = N3.frac (57853200311959939719271820259041739750727262712809109136112173242238801015737693778784445053880979927) (172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P05LogH2 = N3.frac (2035017616747196692713112624714262851830671328974489552299011427019475590816) (10130738431611489751059529632703682948509156043210197999612580099779165976455) := rfl
  have hInt19 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10130738431611489751059529632703682948509156043210197999612580099779165976455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57641318527172825088098110859434411592581743773133222285332612409725580943736050205891746762006411255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34705970609039037724689 : Int) * (2035017616747196692713112624714262851830671328974489552299011427019475590816 : Int) * (57641318527172825088098110859434411592581743773133222285332612409725580943736050205891746762006411255 : Int) = (70627261595704877057903133202442719381839646558628950259853610837740024000547857630899430624856224 : Int) * 5689745018715665261164561 * 10130738431611489751059529632703682948509156043210197999612580099779165976455 := rfl
  have hBridge23 : ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH2) = N3.frac (70627261595704877057903133202442719381839646558628950259853610837740024000547857630899430624856224) (57641318527172825088098110859434411592581743773133222285332612409725580943736050205891746762006411255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57641318527172825088098110859434411592581743773133222285332612409725580943736050205891746762006411255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57641318527172825088098110859434411592581743773133222285332612409725580943736050205891746762006411255 + (70627261595704877057903133202442719381839646558628950259853610837740024000547857630899430624856224 : Int) * 3) * (172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765 : Int) = (57853200311959939719271820259041739750727262712809109136112173242238801015737693778784445053880979927 : Int) * 3 * 57641318527172825088098110859434411592581743773133222285332612409725580943736050205891746762006411255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH2)) = N3.frac (57853200311959939719271820259041739750727262712809109136112173242238801015737693778784445053880979927) (172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57853200311959939719271820259041739750727262712809109136112173242238801015737693778784445053880979927 : Int) * 172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765 = (57853200311959939719271820259041739750727262712809109136112173242238801015737693778784445053880979927 : Int) * 172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH2)) = q11EdgeS001G024082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 1 4 q11EdgeS001G024082P05LogH2 q11EdgeS001G024082P05LogH1 q11EdgeS001G024082P05LogH2_exact hBridge32
theorem q11EdgeS001G024082P05LogH0_exact : hsum (q11EdgeS001G024082P05LogY ^ 2) 0 6 = q11EdgeS001G024082P05LogH0 := by
  have hBridge1 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt2 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge6 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge8 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P05LogH0 = N3.frac (328633688785406478366406630956554141879653263340258140284870726476931429968645461400389438704311827192959575863054904184639956) (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P05LogH1 = N3.frac (57853200311959939719271820259041739750727262712809109136112173242238801015737693778784445053880979927) (172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765) := rfl
  have hInt19 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34705970609039037724689 : Int) * (57853200311959939719271820259041739750727262712809109136112173242238801015737693778784445053880979927 : Int) * (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 : Int) = (669283823221909918796205121944330451853265243395041009291563894116174322352814579186660306477448228655223339669454587105901 : Int) * 5689745018715665261164561 * 172923955581518475264294332578303234777745231319399666855997837229176742831208150617675240286019233765 := rfl
  have hBridge23 : ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH1) = N3.frac (669283823221909918796205121944330451853265243395041009291563894116174322352814579186660306477448228655223339669454587105901) (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 + (669283823221909918796205121944330451853265243395041009291563894116174322352814579186660306477448228655223339669454587105901 : Int) * 1) * (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 : Int) = (328633688785406478366406630956554141879653263340258140284870726476931429968645461400389438704311827192959575863054904184639956 : Int) * 1 * 327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH1)) = N3.frac (328633688785406478366406630956554141879653263340258140284870726476931429968645461400389438704311827192959575863054904184639956) (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328633688785406478366406630956554141879653263340258140284870726476931429968645461400389438704311827192959575863054904184639956 : Int) * 327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 = (328633688785406478366406630956554141879653263340258140284870726476931429968645461400389438704311827192959575863054904184639956 : Int) * 327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P05LogY ^ 2) * q11EdgeS001G024082P05LogH1)) = q11EdgeS001G024082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 0 5 q11EdgeS001G024082P05LogH1 q11EdgeS001G024082P05LogH0 q11EdgeS001G024082P05LogH1_exact hBridge32
theorem q11EdgeS001G024082P05LogP0_exact : (q11EdgeS001G024082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P05LogP0 := by
  have hBridge1 : q11EdgeS001G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082P05LogP1_exact : (q11EdgeS001G024082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P05LogP1 := by
  have hBridge1 : q11EdgeS001G024082P05LogP1 = N3.frac (34705970609039037724689) (5689745018715665261164561) := rfl
  have hBridge2 : q11EdgeS001G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt4 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge8 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge10 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34705970609039037724689 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 1 * 5689745018715665261164561 := rfl
  have hBridge15 : (q11EdgeS001G024082P05LogP0 * (q11EdgeS001G024082P05LogY ^ 2)) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34705970609039037724689 : Int) * 5689745018715665261164561 = (34705970609039037724689 : Int) * 5689745018715665261164561 := rfl
  have hBridge19 : (q11EdgeS001G024082P05LogP0 * (q11EdgeS001G024082P05LogY ^ 2)) = q11EdgeS001G024082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 0 q11EdgeS001G024082P05LogP0 q11EdgeS001G024082P05LogP1 q11EdgeS001G024082P05LogP0_exact hBridge19
theorem q11EdgeS001G024082P05LogP2_exact : (q11EdgeS001G024082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P05LogP2 := by
  have hBridge1 : q11EdgeS001G024082P05LogP2 = N3.frac (1204504395915481515132398859275150894160146721) (32373198377999726033045636421851935303057922322721) := rfl
  have hBridge2 : q11EdgeS001G024082P05LogP1 = N3.frac (34705970609039037724689) (5689745018715665261164561) := rfl
  have hBridge3 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt4 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge8 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge10 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge9.trans hBridge8
  have hInt11 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32373198377999726033045636421851935303057922322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34705970609039037724689 : Int) * (34705970609039037724689 : Int) * (32373198377999726033045636421851935303057922322721 : Int) = (1204504395915481515132398859275150894160146721 : Int) * 5689745018715665261164561 * 5689745018715665261164561 := rfl
  have hBridge15 : (q11EdgeS001G024082P05LogP1 * (q11EdgeS001G024082P05LogY ^ 2)) = N3.frac (1204504395915481515132398859275150894160146721) (32373198377999726033045636421851935303057922322721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32373198377999726033045636421851935303057922322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32373198377999726033045636421851935303057922322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1204504395915481515132398859275150894160146721 : Int) * 32373198377999726033045636421851935303057922322721 = (1204504395915481515132398859275150894160146721 : Int) * 32373198377999726033045636421851935303057922322721 := rfl
  have hBridge19 : (q11EdgeS001G024082P05LogP1 * (q11EdgeS001G024082P05LogY ^ 2)) = q11EdgeS001G024082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 1 q11EdgeS001G024082P05LogP1 q11EdgeS001G024082P05LogP2 q11EdgeS001G024082P05LogP1_exact hBridge19
theorem q11EdgeS001G024082P05LogP3_exact : (q11EdgeS001G024082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P05LogP3 := by
  have hBridge1 : q11EdgeS001G024082P05LogP3 = N3.frac (41803494163101022223262262377169121150814642832858879074570244094769) (184195244211117995473809629685521508154711928058367236356592365450530290481) := rfl
  have hBridge2 : q11EdgeS001G024082P05LogP2 = N3.frac (1204504395915481515132398859275150894160146721) (32373198377999726033045636421851935303057922322721) := rfl
  have hBridge3 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt4 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge8 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge10 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge9.trans hBridge8
  have hInt11 : (32373198377999726033045636421851935303057922322721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184195244211117995473809629685521508154711928058367236356592365450530290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1204504395915481515132398859275150894160146721 : Int) * (34705970609039037724689 : Int) * (184195244211117995473809629685521508154711928058367236356592365450530290481 : Int) = (41803494163101022223262262377169121150814642832858879074570244094769 : Int) * 32373198377999726033045636421851935303057922322721 * 5689745018715665261164561 := rfl
  have hBridge15 : (q11EdgeS001G024082P05LogP2 * (q11EdgeS001G024082P05LogY ^ 2)) = N3.frac (41803494163101022223262262377169121150814642832858879074570244094769) (184195244211117995473809629685521508154711928058367236356592365450530290481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184195244211117995473809629685521508154711928058367236356592365450530290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184195244211117995473809629685521508154711928058367236356592365450530290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41803494163101022223262262377169121150814642832858879074570244094769 : Int) * 184195244211117995473809629685521508154711928058367236356592365450530290481 = (41803494163101022223262262377169121150814642832858879074570244094769 : Int) * 184195244211117995473809629685521508154711928058367236356592365450530290481 := rfl
  have hBridge19 : (q11EdgeS001G024082P05LogP2 * (q11EdgeS001G024082P05LogY ^ 2)) = q11EdgeS001G024082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 2 q11EdgeS001G024082P05LogP2 q11EdgeS001G024082P05LogP3 q11EdgeS001G024082P05LogP2_exact hBridge19
theorem q11EdgeS001G024082P05LogP4_exact : (q11EdgeS001G024082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P05LogP4 := by
  have hBridge1 : q11EdgeS001G024082P05LogP4 = N3.frac (1450830839779719042874573270328924174172656461394710345481699022823110940934284120247051841) (1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841) := rfl
  have hBridge2 : q11EdgeS001G024082P05LogP3 = N3.frac (41803494163101022223262262377169121150814642832858879074570244094769) (184195244211117995473809629685521508154711928058367236356592365450530290481) := rfl
  have hBridge3 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt4 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge8 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge10 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge9.trans hBridge8
  have hInt11 : (184195244211117995473809629685521508154711928058367236356592365450530290481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41803494163101022223262262377169121150814642832858879074570244094769 : Int) * (34705970609039037724689 : Int) * (1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841 : Int) = (1450830839779719042874573270328924174172656461394710345481699022823110940934284120247051841 : Int) * 184195244211117995473809629685521508154711928058367236356592365450530290481 * 5689745018715665261164561 := rfl
  have hBridge15 : (q11EdgeS001G024082P05LogP3 * (q11EdgeS001G024082P05LogY ^ 2)) = N3.frac (1450830839779719042874573270328924174172656461394710345481699022823110940934284120247051841) (1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1450830839779719042874573270328924174172656461394710345481699022823110940934284120247051841 : Int) * 1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841 = (1450830839779719042874573270328924174172656461394710345481699022823110940934284120247051841 : Int) * 1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841 := rfl
  have hBridge19 : (q11EdgeS001G024082P05LogP3 * (q11EdgeS001G024082P05LogY ^ 2)) = q11EdgeS001G024082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 3 q11EdgeS001G024082P05LogP3 q11EdgeS001G024082P05LogP4 q11EdgeS001G024082P05LogP3_exact hBridge19
theorem q11EdgeS001G024082P05LogP5_exact : (q11EdgeS001G024082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P05LogP5 := by
  have hBridge1 : q11EdgeS001G024082P05LogP5 = N3.frac (50352492484082354271176182134854162329911270955003669245647785892910723163552528610208299336572850149432868602449) (5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801) := rfl
  have hBridge2 : q11EdgeS001G024082P05LogP4 = N3.frac (1450830839779719042874573270328924174172656461394710345481699022823110940934284120247051841) (1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841) := rfl
  have hBridge3 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt4 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge8 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge10 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge9.trans hBridge8
  have hInt11 : (1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1450830839779719042874573270328924174172656461394710345481699022823110940934284120247051841 : Int) * (34705970609039037724689 : Int) * (5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801 : Int) = (50352492484082354271176182134854162329911270955003669245647785892910723163552528610208299336572850149432868602449 : Int) * 1048023973221324092510874742898807483501486250420604041551502043813192380795200912834395395672843841 * 5689745018715665261164561 := rfl
  have hBridge15 : (q11EdgeS001G024082P05LogP4 * (q11EdgeS001G024082P05LogY ^ 2)) = N3.frac (50352492484082354271176182134854162329911270955003669245647785892910723163552528610208299336572850149432868602449) (5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50352492484082354271176182134854162329911270955003669245647785892910723163552528610208299336572850149432868602449 : Int) * 5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801 = (50352492484082354271176182134854162329911270955003669245647785892910723163552528610208299336572850149432868602449 : Int) * 5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801 := rfl
  have hBridge19 : (q11EdgeS001G024082P05LogP4 * (q11EdgeS001G024082P05LogY ^ 2)) = q11EdgeS001G024082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 4 q11EdgeS001G024082P05LogP4 q11EdgeS001G024082P05LogP5 q11EdgeS001G024082P05LogP4_exact hBridge19
theorem q11EdgeS001G024082P05LogP6_exact : (q11EdgeS001G024082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P05LogP6 := by
  have hBridge1 : q11EdgeS001G024082P05LogP6 = N3.frac (1747532124244421234409964741693920571369610088402393497311948773712280794152339424821235512874046643458022428008079512255430916253163361) (33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361) := rfl
  have hBridge2 : q11EdgeS001G024082P05LogP5 = N3.frac (50352492484082354271176182134854162329911270955003669245647785892910723163552528610208299336572850149432868602449) (5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801) := rfl
  have hBridge3 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hInt4 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge8 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge10 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge9.trans hBridge8
  have hInt11 : (5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50352492484082354271176182134854162329911270955003669245647785892910723163552528610208299336572850149432868602449 : Int) * (34705970609039037724689 : Int) * (33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361 : Int) = (1747532124244421234409964741693920571369610088402393497311948773712280794152339424821235512874046643458022428008079512255430916253163361 : Int) * 5962989181130628517229280469720178389596363601761147259555984774233004648114411760385505061778806890260079136788826356318801 * 5689745018715665261164561 := rfl
  have hBridge15 : (q11EdgeS001G024082P05LogP5 * (q11EdgeS001G024082P05LogY ^ 2)) = N3.frac (1747532124244421234409964741693920571369610088402393497311948773712280794152339424821235512874046643458022428008079512255430916253163361) (33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1747532124244421234409964741693920571369610088402393497311948773712280794152339424821235512874046643458022428008079512255430916253163361 : Int) * 33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361 = (1747532124244421234409964741693920571369610088402393497311948773712280794152339424821235512874046643458022428008079512255430916253163361 : Int) * 33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361 := rfl
  have hBridge19 : (q11EdgeS001G024082P05LogP5 * (q11EdgeS001G024082P05LogY ^ 2)) = q11EdgeS001G024082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05LogY ^ 2) 5 q11EdgeS001G024082P05LogP5 q11EdgeS001G024082P05LogP6 q11EdgeS001G024082P05LogP5_exact hBridge19
def q11EdgeS001G024082P05LogPositive : QI := ⟨((934219429149 : Rat) / 1099511627776), ((467109714575 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082P05LogPositive_exact : logPos q11EdgeS001G024082P05LogArgument q11EdgeS001G024082P05LogK = q11EdgeS001G024082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082P05LogArgument q11EdgeS001G024082P05LogK q11EdgeS001G024082P05LogDown q11EdgeS001G024082P05LogUp q11EdgeS001G024082P05LogY q11EdgeS001G024082P05LogH0 q11EdgeS001G024082P05LogP6 q11EdgeS001G024082P05LogPositive
    q11EdgeS001G024082P05LogDown_exact q11EdgeS001G024082P05LogUp_exact q11EdgeS001G024082P05LogY_exact q11EdgeS001G024082P05LogH0_exact q11EdgeS001G024082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P05LogDown = N3.frac (1285807013143) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082P05LogUp = N3.frac (160725876643) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G024082P05LogY = N3.frac (186295385367) (2385318640919) := rfl
  have hBridge7 : q11EdgeS001G024082P05LogH0 = N3.frac (328633688785406478366406630956554141879653263340258140284870726476931429968645461400389438704311827192959575863054904184639956) (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055) := rfl
  have hBridge8 : q11EdgeS001G024082P05LogP6 = N3.frac (1747532124244421234409964741693920571369610088402393497311948773712280794152339424821235512874046643458022428008079512255430916253163361) (33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1285807013143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285807013142 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2385318640919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385318640918 rfl
  have hInt15 : (0 : Int) * 2385318640919 ≤ (186295385367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186295385367 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G024082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186295385367 : Int) * (328633688785406478366406630956554141879653263340258140284870726476931429968645461400389438704311827192959575863054904184639956 : Int) * (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 : Int) = (61222939696856046053008071941075405695869998430312523889628739148797190981643178958581073967296597011448314054660684992956761525165923852 : Int) * 2385318640919 * 327964404962184568447610425834609811427799998096863099275579162582815255646292646821202778397834378964304352523385449597534055 := rfl
  have hBridge21 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0) = N3.frac (61222939696856046053008071941075405695869998430312523889628739148797190981643178958581073967296597011448314054660684992956761525165923852) (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (61222939696856046053008071941075405695869998430312523889628739148797190981643178958581073967296597011448314054660684992956761525165923852 : Int) * (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 : Int) = (122445879393712092106016143882150811391739996860625047779257478297594381963286357917162147934593194022896628109321369985913523050331847704 : Int) * 1 * 782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) = N3.frac (122445879393712092106016143882150811391739996860625047779257478297594381963286357917162147934593194022896628109321369985913523050331847704) (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80928823669543113412215866055317288809262451096507521813143563626348067817514710362448226337758748044870608278626294527089816216289588100979797110930098904280759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186295385367 : Int) * (1747532124244421234409964741693920571369610088402393497311948773712280794152339424821235512874046643458022428008079512255430916253163361 : Int) * (80928823669543113412215866055317288809262451096507521813143563626348067817514710362448226337758748044870608278626294527089816216289588100979797110930098904280759 : Int) = (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487 : Int) * 2385318640919 * 33927887989993397422749328711828058209905434521571687163698675965115077709523099164393608312925866376196908048687925412910709808491097770894239211361 := rfl
  have hBridge31 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) = N3.frac (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487) (80928823669543113412215866055317288809262451096507521813143563626348067817514710362448226337758748044870608278626294527089816216289588100979797110930098904280759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2385318640919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (186295385367 : Int) * (186295385367 : Int) * (5689745018715665261164561 : Int) = (34705970609039037724689 : Int) * 2385318640919 * 2385318640919 := rfl
  have hBridge36 : (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) = N3.frac (34705970609039037724689) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G024082P05LogY ^ 2) = (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogY) := pow_two q11EdgeS001G024082P05LogY
  have hBridge38 : (q11EdgeS001G024082P05LogY ^ 2) = N3.frac (34705970609039037724689) (5689745018715665261164561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5689745018715665261164561 - (34705970609039037724689 : Int) * 1) * (5689745018715665261164561 : Int) = (5655039048106626223439872 : Int) * 1 * 5689745018715665261164561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2)) = N3.frac (5655039048106626223439872) (5689745018715665261164561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80928823669543113412215866055317288809262451096507521813143563626348067817514710362448226337758748044870608278626294527089816216289588100979797110930098904280759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5689745018715665261164561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80435178810861331686198720716666455601035765142479585187467518478461122696602630818786226055796774789273171993228358966114944435361040682200933566205347934240768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5655039048106626223439872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487 : Int) * 5689745018715665261164561 * (80435178810861331686198720716666455601035765142479585187467518478461122696602630818786226055796774789273171993228358966114944435361040682200933566205347934240768 : Int) = (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487 : Int) * 80928823669543113412215866055317288809262451096507521813143563626348067817514710362448226337758748044870608278626294527089816216289588100979797110930098904280759 * (5655039048106626223439872 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))) = N3.frac (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487) (80435178810861331686198720716666455601035765142479585187467518478461122696602630818786226055796774789273171993228358966114944435361040682200933566205347934240768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80435178810861331686198720716666455601035765142479585187467518478461122696602630818786226055796774789273171993228358966114944435361040682200933566205347934240768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487 : Int) * (40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384 : Int) = (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487 : Int) * 1 * 80435178810861331686198720716666455601035765142479585187467518478461122696602630818786226055796774789273171993228358966114944435361040682200933566205347934240768 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2)))) = N3.frac (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487) (40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G024082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G024082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G024082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G024082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((160725876643 : Int) * 1099511627776 - (1285807013143 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G024082P05LogUp - q11EdgeS001G024082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285807013143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1285807013143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1285807013143 : Int) = (1 : Int) * 1099511627776 * (1285807013143 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G024082P05LogUp - q11EdgeS001G024082P05LogDown) / q11EdgeS001G024082P05LogDown) = N3.frac (1) (1285807013143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((122445879393712092106016143882150811391739996860625047779257478297594381963286357917162147934593194022896628109321369985913523050331847704 : Int) * 40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384 - (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487 : Int) * 782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545) * (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) = (346218114625580288468030703819890309989371337808537813456564613175074129329325193344234948698353611612823178338595224251009926407399913815413099816778289756010159 : Int) * 782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 * 40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) = N3.frac (346218114625580288468030703819890309989371337808537813456564613175074129329325193344234948698353611612823178338595224251009926407399913815413099816778289756010159) (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G024082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((346218114625580288468030703819890309989371337808537813456564613175074129329325193344234948698353611612823178338595224251009926407399913815413099816778289756010159 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120) * (210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 : Int) = (179237088529265300528939396610348625880100767340889139477681485032279599779130253834353055010003156705690898214379313195904632987185312759144933047114155281201905732670096081279 : Int) * 2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) + ((q11EdgeS001G024082P05LogK : Rat) * L2.lo)) = N3.frac (179237088529265300528939396610348625880100767340889139477681485032279599779130253834353055010003156705690898214379313195904632987185312759144933047114155281201905732670096081279) (210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((122445879393712092106016143882150811391739996860625047779257478297594381963286357917162147934593194022896628109321369985913523050331847704 : Int) * 40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384 + (325557170527326577564282222418751545204390338411454833946904375412492429727122873251659194955936409175745137713494186925202901882028972070299938487 : Int) * 782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545) * (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) = (346218114625616099756788709743422381033837400478510296393789873206808288810620567511504932214411294124268331343604556216158410767961686134620123003706022749243729 : Int) * 782299608714206634398688630604986321667622766354560274481226661538637023383074317296494676960829033123988860975358048798769707606418996545 * 40217589405430665843099360358333227800517882571239792593733759239230561348301315409393113027898387394636585996614179483057472217680520341100466783102673967120384 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) = N3.frac (346218114625616099756788709743422381033837400478510296393789873206808288810620567511504932214411294124268331343604556216158410767961686134620123003706022749243729) (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285807013143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((346218114625616099756788709743422381033837400478510296393789873206808288810620567511504932214411294124268331343604556216158410767961686134620123003706022749243729 : Int) * 1285807013143 + (1 : Int) * 2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120) * (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) = (346218114627336394789160480165350622336229946242908261687131510592719406571783681524097619048446991672036572173205750646088626950480003179973109642980985689311569 : Int) * 2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 * 1285807013143 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) + ((q11EdgeS001G024082P05LogUp - q11EdgeS001G024082P05LogDown) / q11EdgeS001G024082P05LogDown)) = N3.frac (346218114627336394789160480165350622336229946242908261687131510592719406571783681524097619048446991672036572173205750646088626950480003179973109642980985689311569) (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G024082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((346218114627336394789160480165350622336229946242908261687131510592719406571783681524097619048446991672036572173205750646088626950480003179973109642980985689311569 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120) * (210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 : Int) = (179237088529432775878684359661454029681849908390663192646893385834802589608681363619244217045396867071628132620959755405318515507183278498979544062259945815418017456862777114241 : Int) * 2211967417298686621370464819708327529028483541418188592655356758157680874156572347516621216534411306705012229813779871568160971972428618760525673070647068191621120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) + ((q11EdgeS001G024082P05LogUp - q11EdgeS001G024082P05LogDown) / q11EdgeS001G024082P05LogDown)) + ((q11EdgeS001G024082P05LogK : Rat) * L2.hi)) = N3.frac (179237088529432775878684359661454029681849908390663192646893385834802589608681363619244217045396867071628132620959755405318515507183278498979544062259945815418017456862777114241) (210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934219429149 : Int) * 210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 ≤ (179237088529265300528939396610348625880100767340889139477681485032279599779130253834353055010003156705690898214379313195904632987185312759144933047114155281201905732670096081279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13823659372162819770448827002193653890869263039912347165799990152573624334222248662152973730214098326161145585931936324119898878226412808974392370089432753403245125392090005504 rfl
  have hInt114 : (179237088529265300528939396610348625880100767340889139477681485032279599779130253834353055010003156705690898214379313195904632987185312759144933047114155281201905732670096081279 : Int) * 1099511627776 < ((934219429149 : Int)+1) * 210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197125992088359509690693218944721736984802461414794664310273919431250616746688657892700581618602897934006188952888318151298284636600230062932429173665818958596754874607909994495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) + ((q11EdgeS001G024082P05LogK : Rat) * L2.lo))) = N3.frac (934219429149) 1099511627776 := root129_rdn_cert (934219429149 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934219429150 : Int)-1) * 210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 < (179237088529432775878684359661454029681849908390663192646893385834802589608681363619244217045396867071628132620959755405318515507183278498979544062259945815418017456862777114241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197964753782602050548326837213170525537759900129260965618893265304607131307185029194064783214147324553096565144487776779116081692459695095702332600379058785975927143001820758015 rfl
  have hInt118 : (179237088529432775878684359661454029681849908390663192646893385834802589608681363619244217045396867071628132620959755405318515507183278498979544062259945815418017456862777114241 : Int) * 1099511627776 ≤ (934219429150 : Int) * 210949651460522329461142045946915390875671724454707011476073909583824241080910906554853555348816996260167334538820254475418183514826642871906821543755251712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12984897677920278912815208733744865337911824325446045857180644279217109773725877360788772134669671707070769394332477696302101822366947776204488943376192926024072856998179241984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) + ((q11EdgeS001G024082P05LogUp - q11EdgeS001G024082P05LogDown) / q11EdgeS001G024082P05LogDown)) + ((q11EdgeS001G024082P05LogK : Rat) * L2.hi))) = N3.frac (934219429150) 1099511627776 := root129_rup_cert (934219429150 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G024082P05LogPositive.lo = N3.frac (934219429149) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G024082P05LogPositive.hi = N3.frac (467109714575) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934219429149 : Int) * 1099511627776 = (934219429149 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) + ((q11EdgeS001G024082P05LogK : Rat) * L2.lo))) = q11EdgeS001G024082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934219429150 : Int) * 549755813888 = (467109714575 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P05LogY * q11EdgeS001G024082P05LogP6) / ((1 : Rat) - (q11EdgeS001G024082P05LogY ^ 2))))) + ((q11EdgeS001G024082P05LogUp - q11EdgeS001G024082P05LogDown) / q11EdgeS001G024082P05LogDown)) + ((q11EdgeS001G024082P05LogK : Rat) * L2.hi))) = q11EdgeS001G024082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G024082P05LogValue : QI := ⟨((934219429149 : Rat) / 1099511627776), ((467109714575 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082P05LogValue_exact : logI q11EdgeS001G024082P05LogArgument = q11EdgeS001G024082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082P05LogArgument q11EdgeS001G024082P05LogK q11EdgeS001G024082P05LogPositive q11EdgeS001G024082P05LogValue q11EdgeS001G024082P05LogK_exact q11EdgeS001G024082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P05LogArgument = N3.frac (918105562186146066086754283279555698338729) (392542477537826306683243674996369006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392542477537826306683243674996369006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392542477537826306683243674996369006249999 rfl
  have hInt7 : (0 : Int) * 392542477537826306683243674996369006250000 < (918105562186146066086754283279555698338729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918105562186146066086754283279555698338728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P05LogPositive.lo = N3.frac (934219429149) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082P05LogPositive.hi = N3.frac (467109714575) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G024082P05LogValue.lo = N3.frac (934219429149) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082P05LogValue.hi = N3.frac (467109714575) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (934219429149 : Int) * 1099511627776 = (934219429149 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082P05LogPositive.lo = q11EdgeS001G024082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467109714575 : Int) * 549755813888 = (467109714575 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G024082P05LogPositive.hi = q11EdgeS001G024082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082P05AtanMagnitude : Rat := ((30824331832888045267 : Rat) / 2285903762500000000)
def q11EdgeS001G024082P05AtanReduced : Rat := ((2285903762500000000 : Rat) / 30824331832888045267)
def q11EdgeS001G024082P05AtanRatio : Rat := ((2285903762500000000 : Rat) / 30824331832888045267)
def q11EdgeS001G024082P05AtanDown : Rat := ((40769379535 : Rat) / 549755813888)
def q11EdgeS001G024082P05AtanUp : Rat := ((81538759071 : Rat) / 1099511627776)
def q11EdgeS001G024082P05AtanIndex : Nat := 0
theorem q11EdgeS001G024082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082P05AtanArgument = q11EdgeS001G024082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082P05AtanArgument = N3.frac (30824331832888045267) (2285903762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2285903762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2285903762499999999 rfl
  have hInt5 : (0 : Int) * 2285903762500000000 ≤ (30824331832888045267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30824331832888045267 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082P05AtanMagnitude = N3.frac (30824331832888045267) (2285903762500000000) := rfl
  have hInt8 : (2285903762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2285903762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30824331832888045267 : Int) * 2285903762500000000 = (30824331832888045267 : Int) * 2285903762500000000 := rfl
  have hBridge11 : q11EdgeS001G024082P05AtanArgument = q11EdgeS001G024082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082P05AtanMagnitude = q11EdgeS001G024082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G024082P05AtanMagnitude = N3.frac (30824331832888045267) (2285903762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2285903762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2285903762499999999 rfl
  have hInt5 : (1 : Int) * 2285903762500000000 < (30824331832888045267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28538428070388045266 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2285903762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2285903762500000000 * (30824331832888045267 : Int) = (2285903762500000000 : Int) * 1 * (30824331832888045267 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082P05AtanMagnitude) = N3.frac (2285903762500000000) (30824331832888045267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082P05AtanReduced = N3.frac (2285903762500000000) (30824331832888045267) := rfl
  have hInt14 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2285903762500000000 : Int) * 30824331832888045267 = (2285903762500000000 : Int) * 30824331832888045267 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082P05AtanMagnitude) = q11EdgeS001G024082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082P05AtanIndex_exact : atIdx q11EdgeS001G024082P05AtanReduced = q11EdgeS001G024082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G024082P05AtanReduced = N3.frac (2285903762500000000) (30824331832888045267) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30824331832888045267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30824331832888045266 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2285903762500000000 : Int) * 8 < (1 : Int) * 30824331832888045267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12537101732888045266 rfl
  have hBridge13 : q11EdgeS001G024082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082P05AtanIndex]
theorem q11EdgeS001G024082P05AtanRatio_exact : (q11EdgeS001G024082P05AtanReduced - (q11EdgeS001G024082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082P05AtanReduced * ((q11EdgeS001G024082P05AtanIndex : Rat) / 4)) = q11EdgeS001G024082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G024082P05AtanReduced = N3.frac (2285903762500000000) (30824331832888045267) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2285903762500000000 : Int) * 1 - (0 : Int) * 30824331832888045267) * (30824331832888045267 : Int) = (2285903762500000000 : Int) * 30824331832888045267 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082P05AtanReduced - ((q11EdgeS001G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2285903762500000000) (30824331832888045267) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2285903762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30824331832888045267 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082P05AtanReduced * ((q11EdgeS001G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082P05AtanReduced * ((q11EdgeS001G024082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2285903762500000000 : Int) * 1 * (30824331832888045267 : Int) = (2285903762500000000 : Int) * 30824331832888045267 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P05AtanReduced - ((q11EdgeS001G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P05AtanReduced * ((q11EdgeS001G024082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2285903762500000000) (30824331832888045267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082P05AtanRatio = N3.frac (2285903762500000000) (30824331832888045267) := rfl
  have hInt35 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30824331832888045267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2285903762500000000 : Int) * 30824331832888045267 = (2285903762500000000 : Int) * 30824331832888045267 := rfl
  have hBridge38 : ((q11EdgeS001G024082P05AtanReduced - ((q11EdgeS001G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P05AtanReduced * ((q11EdgeS001G024082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082P05AtanDown_exact : rdn q11EdgeS001G024082P05AtanRatio = q11EdgeS001G024082P05AtanDown := by
  have hBridge1 : q11EdgeS001G024082P05AtanRatio = N3.frac (2285903762500000000) (30824331832888045267) := rfl
  have hInt2 : 0 < (30824331832888045267 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81538759070 : Int) * 30824331832888045267 ≤ (2285903762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30068081890833178310 rfl
  have hInt4 : (2285903762500000000 : Int) * 1099511627776 < ((81538759070 : Int)+1) * 30824331832888045267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756249942054866956 rfl
  have hBridge5 : (rdn q11EdgeS001G024082P05AtanRatio) = N3.frac (81538759070) 1099511627776 := root129_rdn_cert (81538759070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81538759070 : Int) * 549755813888 = (40769379535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082P05AtanRatio) = q11EdgeS001G024082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082P05AtanUp_exact : rup q11EdgeS001G024082P05AtanRatio = q11EdgeS001G024082P05AtanUp := by
  have hBridge1 : q11EdgeS001G024082P05AtanRatio = N3.frac (2285903762500000000) (30824331832888045267) := rfl
  have hInt2 : 0 < (30824331832888045267 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81538759071 : Int)-1) * 30824331832888045267 < (2285903762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30068081890833178309 rfl
  have hInt4 : (2285903762500000000 : Int) * 1099511627776 ≤ (81538759071 : Int) * 30824331832888045267 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 756249942054866957 rfl
  have hBridge5 : (rup q11EdgeS001G024082P05AtanRatio) = N3.frac (81538759071) 1099511627776 := root129_rup_cert (81538759071 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P05AtanUp = N3.frac (81538759071) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81538759071 : Int) * 1099511627776 = (81538759071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082P05AtanRatio) = q11EdgeS001G024082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082P05AtanH0 : Rat := ((1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G024082P05AtanH1 : Rat := ((1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G024082P05AtanH2 : Rat := ((19056806785765274130996216699774097233320926787283943212387370705047009637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G024082P05AtanH3 : Rat := ((9004534352190587304209342408075179139216300666239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G024082P05AtanH4 : Rat := ((3309586723171210339095959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G024082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P05AtanP1 : Rat := ((1662142307668876816225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G024082P05AtanP2 : Rat := ((2762717050942819158285469257433292423250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G024082P05AtanP3 : Rat := ((4592028894490251346001562049247668573579509828075168215241390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G024082P05AtanP4 : Rat := ((7632605503570187628212737334753713164638412925565883152393413211117648756091562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G024082P05AtanP5 : Rat := ((12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G024082P05AtanP6 : Rat := ((21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G024082P05AtanH6_exact : hsum (-q11EdgeS001G024082P05AtanDown ^ 2) 6 0 = q11EdgeS001G024082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge8 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (-1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082P05AtanH5_exact : hsum (-q11EdgeS001G024082P05AtanDown ^ 2) 5 1 = q11EdgeS001G024082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge8 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (-1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1662142307668876816225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH6)) = q11EdgeS001G024082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P05AtanDown ^ 2) 5 0 q11EdgeS001G024082P05AtanH6 q11EdgeS001G024082P05AtanH5 q11EdgeS001G024082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fcde88a0b4601a20 : q11EdgeS001G024082P05AtanH4 = N3.frac (3309586723171210339095959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanH4_exact : hsum (-q11EdgeS001G024082P05AtanDown ^ 2) 4 2 = q11EdgeS001G024082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge8 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (-1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P05AtanH4 = N3.frac (3309586723171210339095959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcde88a0b4601a20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1662142307668876816225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1662142307668876816225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH5) = N3.frac (-1662142307668876816225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1662142307668876816225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309586723171210339095959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH5)) = N3.frac (3309586723171210339095959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309586723171210339095959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309586723171210339095959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH5)) = q11EdgeS001G024082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P05AtanDown ^ 2) 4 1 q11EdgeS001G024082P05AtanH5 q11EdgeS001G024082P05AtanH4 q11EdgeS001G024082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33afb43a516f44ce : q11EdgeS001G024082P05AtanH3 = N3.frac (9004534352190587304209342408075179139216300666239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanH3_exact : hsum (-q11EdgeS001G024082P05AtanDown ^ 2) 3 3 = q11EdgeS001G024082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge8 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (-1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P05AtanH3 = N3.frac (9004534352190587304209342408075179139216300666239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33afb43a516f44ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P05AtanH4 = N3.frac (3309586723171210339095959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcde88a0b4601a20
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1662142307668876816225 : Int) * (3309586723171210339095959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5501004113482071739422499193831720700683134775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH4) = N3.frac (-5501004113482071739422499193831720700683134775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5501004113482071739422499193831720700683134775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9004534352190587304209342408075179139216300666239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH4)) = N3.frac (9004534352190587304209342408075179139216300666239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9004534352190587304209342408075179139216300666239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9004534352190587304209342408075179139216300666239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH4)) = q11EdgeS001G024082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P05AtanDown ^ 2) 3 2 q11EdgeS001G024082P05AtanH4 q11EdgeS001G024082P05AtanH3 q11EdgeS001G024082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7549ab4c874e6f9a : q11EdgeS001G024082P05AtanH2 = N3.frac (19056806785765274130996216699774097233320926787283943212387370705047009637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanH2_exact : hsum (-q11EdgeS001G024082P05AtanDown ^ 2) 2 4 = q11EdgeS001G024082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge8 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (-1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P05AtanH2 = N3.frac (19056806785765274130996216699774097233320926787283943212387370705047009637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7549ab4c874e6f9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P05AtanH3 = N3.frac (9004534352190587304209342408075179139216300666239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33afb43a516f44ce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1662142307668876816225 : Int) * (9004534352190587304209342408075179139216300666239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14966817507633737554585310091563464174709456714473663704629288664927775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH3) = N3.frac (-14966817507633737554585310091563464174709456714473663704629288664927775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14966817507633737554585310091563464174709456714473663704629288664927775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19056806785765274130996216699774097233320926787283943212387370705047009637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH3)) = N3.frac (19056806785765274130996216699774097233320926787283943212387370705047009637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19056806785765274130996216699774097233320926787283943212387370705047009637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19056806785765274130996216699774097233320926787283943212387370705047009637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH3)) = q11EdgeS001G024082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P05AtanDown ^ 2) 2 3 q11EdgeS001G024082P05AtanH3 q11EdgeS001G024082P05AtanH2 q11EdgeS001G024082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02151faf563cf4c9 : q11EdgeS001G024082P05AtanH1 = N3.frac (1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanH1_exact : hsum (-q11EdgeS001G024082P05AtanDown ^ 2) 1 5 = q11EdgeS001G024082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge8 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (-1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P05AtanH1 = N3.frac (1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_02151faf563cf4c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P05AtanH2 = N3.frac (19056806785765274130996216699774097233320926787283943212387370705047009637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7549ab4c874e6f9a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1662142307668876816225 : Int) * (19056806785765274130996216699774097233320926787283943212387370705047009637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-6335024961538360750971824808907909473579887471148302825647867414463283328017017980790690592065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH2) = N3.frac (-6335024961538360750971824808907909473579887471148302825647867414463283328017017980790690592065) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-6335024961538360750971824808907909473579887471148302825647867414463283328017017980790690592065 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH2)) = N3.frac (1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH2)) = q11EdgeS001G024082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P05AtanDown ^ 2) 1 4 q11EdgeS001G024082P05AtanH2 q11EdgeS001G024082P05AtanH1 q11EdgeS001G024082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91c19b54943dce41 : q11EdgeS001G024082P05AtanH0 = N3.frac (1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanH0_exact : hsum (-q11EdgeS001G024082P05AtanDown ^ 2) 0 6 = q11EdgeS001G024082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge8 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (-1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P05AtanH0 = N3.frac (1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91c19b54943dce41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P05AtanH1 = N3.frac (1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_02151faf563cf4c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1662142307668876816225 : Int) * (1921059526982720346410161042867523881437454271374112595056252958393867797356857853328991505042111 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3193074315348339725904930709929709666012799837093810358330300675506257588940463896462926121278680365072715240233050975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH1) = N3.frac (-3193074315348339725904930709929709666012799837093810358330300675506257588940463896462926121278680365072715240233050975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3193074315348339725904930709929709666012799837093810358330300675506257588940463896462926121278680365072715240233050975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH1)) = N3.frac (1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P05AtanDown ^ 2)) * q11EdgeS001G024082P05AtanH1)) = q11EdgeS001G024082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P05AtanDown ^ 2) 0 5 q11EdgeS001G024082P05AtanH1 q11EdgeS001G024082P05AtanH0 q11EdgeS001G024082P05AtanH1_exact hBridge33
theorem q11EdgeS001G024082P05AtanP0_exact : (q11EdgeS001G024082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3d8bd5415efc446 : q11EdgeS001G024082P05AtanP1 = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanP1_exact : (q11EdgeS001G024082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G024082P05AtanP1 = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3d8bd5415efc446
  have hBridge2 : q11EdgeS001G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge10 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1662142307668876816225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P05AtanP0 * (q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1662142307668876816225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1662142307668876816225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P05AtanP0 * (q11EdgeS001G024082P05AtanDown ^ 2)) = q11EdgeS001G024082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05AtanDown ^ 2) 0 q11EdgeS001G024082P05AtanP0 q11EdgeS001G024082P05AtanP1 q11EdgeS001G024082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c859814cfa5b68aa : q11EdgeS001G024082P05AtanP2 = N3.frac (2762717050942819158285469257433292423250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanP2_exact : (q11EdgeS001G024082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G024082P05AtanP2 = N3.frac (2762717050942819158285469257433292423250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c859814cfa5b68aa
  have hBridge2 : q11EdgeS001G024082P05AtanP1 = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3d8bd5415efc446
  have hBridge3 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge10 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1662142307668876816225 : Int) * (1662142307668876816225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2762717050942819158285469257433292423250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P05AtanP1 * (q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (2762717050942819158285469257433292423250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2762717050942819158285469257433292423250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2762717050942819158285469257433292423250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P05AtanP1 * (q11EdgeS001G024082P05AtanDown ^ 2)) = q11EdgeS001G024082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05AtanDown ^ 2) 1 q11EdgeS001G024082P05AtanP1 q11EdgeS001G024082P05AtanP2 q11EdgeS001G024082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_70b4fa9ce7365d76 : q11EdgeS001G024082P05AtanP3 = N3.frac (4592028894490251346001562049247668573579509828075168215241390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanP3_exact : (q11EdgeS001G024082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G024082P05AtanP3 = N3.frac (4592028894490251346001562049247668573579509828075168215241390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70b4fa9ce7365d76
  have hBridge2 : q11EdgeS001G024082P05AtanP2 = N3.frac (2762717050942819158285469257433292423250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c859814cfa5b68aa
  have hBridge3 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge10 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2762717050942819158285469257433292423250625 : Int) * (1662142307668876816225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4592028894490251346001562049247668573579509828075168215241390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P05AtanP2 * (q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (4592028894490251346001562049247668573579509828075168215241390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4592028894490251346001562049247668573579509828075168215241390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4592028894490251346001562049247668573579509828075168215241390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P05AtanP2 * (q11EdgeS001G024082P05AtanDown ^ 2)) = q11EdgeS001G024082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05AtanDown ^ 2) 2 q11EdgeS001G024082P05AtanP2 q11EdgeS001G024082P05AtanP3 q11EdgeS001G024082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_99f768ab3d053dfb : q11EdgeS001G024082P05AtanP4 = N3.frac (7632605503570187628212737334753713164638412925565883152393413211117648756091562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanP4_exact : (q11EdgeS001G024082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G024082P05AtanP4 = N3.frac (7632605503570187628212737334753713164638412925565883152393413211117648756091562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_99f768ab3d053dfb
  have hBridge2 : q11EdgeS001G024082P05AtanP3 = N3.frac (4592028894490251346001562049247668573579509828075168215241390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70b4fa9ce7365d76
  have hBridge3 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge10 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4592028894490251346001562049247668573579509828075168215241390625 : Int) * (1662142307668876816225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7632605503570187628212737334753713164638412925565883152393413211117648756091562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P05AtanP3 * (q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (7632605503570187628212737334753713164638412925565883152393413211117648756091562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7632605503570187628212737334753713164638412925565883152393413211117648756091562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7632605503570187628212737334753713164638412925565883152393413211117648756091562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P05AtanP3 * (q11EdgeS001G024082P05AtanDown ^ 2)) = q11EdgeS001G024082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05AtanDown ^ 2) 3 q11EdgeS001G024082P05AtanP3 q11EdgeS001G024082P05AtanP4 q11EdgeS001G024082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1f75b2438c352edb : q11EdgeS001G024082P05AtanP5 = N3.frac (12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanP5_exact : (q11EdgeS001G024082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G024082P05AtanP5 = N3.frac (12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f75b2438c352edb
  have hBridge2 : q11EdgeS001G024082P05AtanP4 = N3.frac (7632605503570187628212737334753713164638412925565883152393413211117648756091562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_99f768ab3d053dfb
  have hBridge3 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge10 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7632605503570187628212737334753713164638412925565883152393413211117648756091562890625 : Int) * (1662142307668876816225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P05AtanP4 * (q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P05AtanP4 * (q11EdgeS001G024082P05AtanDown ^ 2)) = q11EdgeS001G024082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05AtanDown ^ 2) 4 q11EdgeS001G024082P05AtanP4 q11EdgeS001G024082P05AtanP5 q11EdgeS001G024082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6c7aa9f25230379f : q11EdgeS001G024082P05AtanP6 = N3.frac (21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanP6_exact : (q11EdgeS001G024082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G024082P05AtanP6 = N3.frac (21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6c7aa9f25230379f
  have hBridge2 : q11EdgeS001G024082P05AtanP5 = N3.frac (12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f75b2438c352edb
  have hBridge3 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40769379535 : Int) * (40769379535 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1662142307668876816225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P05AtanDown ^ 2) = (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanDown) := pow_two q11EdgeS001G024082P05AtanDown
  have hBridge10 : (q11EdgeS001G024082P05AtanDown ^ 2) = N3.frac (1662142307668876816225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12686476525230321269509817491957387811750618186978907194401016235784639469178937320141382332740607900390625 : Int) * (1662142307668876816225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P05AtanP5 * (q11EdgeS001G024082P05AtanDown ^ 2)) = N3.frac (21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P05AtanP5 * (q11EdgeS001G024082P05AtanDown ^ 2)) = q11EdgeS001G024082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P05AtanDown ^ 2) 5 q11EdgeS001G024082P05AtanP5 q11EdgeS001G024082P05AtanP6 q11EdgeS001G024082P05AtanP5_exact hBridge19
def q11EdgeS001G024082P05AtanSeries : QI := ⟨((279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Rat) / (9009 * 2 ^ 507)), ((279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G024082P05AtanShifted : QI := ⟨((279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Rat) / (9009 * 2 ^ 507)), ((279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G024082P05AtanPositive : QI := ⟨((538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221 : Rat) / (859165191650390625 * 2 ^ 507)), ((538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G024082P05AtanValue : QI := ⟨((3214295023 : Rat) / 2147483648), ((822859525889 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0ee80cbe18b0dfd9 : q11EdgeS001G024082P05AtanSeries.lo = N3.frac (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa8481290e91c099 : q11EdgeS001G024082P05AtanSeries.hi = N3.frac (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanSeries_exact : atser q11EdgeS001G024082P05AtanRatio = q11EdgeS001G024082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082P05AtanRatio q11EdgeS001G024082P05AtanDown q11EdgeS001G024082P05AtanUp q11EdgeS001G024082P05AtanH0 q11EdgeS001G024082P05AtanP6 q11EdgeS001G024082P05AtanSeries
    q11EdgeS001G024082P05AtanDown_exact q11EdgeS001G024082P05AtanUp_exact q11EdgeS001G024082P05AtanH0_exact q11EdgeS001G024082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P05AtanDown = N3.frac (40769379535) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082P05AtanUp = N3.frac (81538759071) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P05AtanH0 = N3.frac (1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_91c19b54943dce41
  have hBridge7 : q11EdgeS001G024082P05AtanP6 = N3.frac (21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6c7aa9f25230379f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (40769379535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40769379535 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (40769379535 : Int) * (1744364704507139602297095055811639849816883796286589680258512408389599994420503821140982610815377098135982849385854852257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (71116666685509699563279226158356752507914935741799598305273589292142520319363402670014476803167304728052825826862658132086984360495 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanH0) = N3.frac (71116666685509699563279226158356752507914935741799598305273589292142520319363402670014476803167304728052825826862658132086984360495) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40769379535 : Int) * (21086729367833359928563474980814633413518126324872651301022635804712235488160497836012076406235517029731701029856238183837890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (859692872749028871561864798831308633117613091740807831433103372748393270075111335270922533849234634382087598507359341004246065804443359375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanP6) = N3.frac (859692872749028871561864798831308633117613091740807831433103372748393270075111335270922533849234634382087598507359341004246065804443359375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (859692872749028871561864798831308633117613091740807831433103372748393270075111335270922533849234634382087598507359341004246065804443359375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (859692872749028871561864798831308633117613091740807831433103372748393270075111335270922533849234634382087598507359341004246065804443359375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanP6) / (13 : Rat)) = N3.frac (859692872749028871561864798831308633117613091740807831433103372748393270075111335270922533849234634382087598507359341004246065804443359375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((71116666685509699563279226158356752507914935741799598305273589292142520319363402670014476803167304728052825826862658132086984360495 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (859692872749028871561864798831308633117613091740807831433103372748393270075111335270922533849234634382087598507359341004246065804443359375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanH0) - ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanP6) / (13 : Rat))) = N3.frac (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((71116666685509699563279226158356752507914935741799598305273589292142520319363402670014476803167304728052825826862658132086984360495 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (859692872749028871561864798831308633117613091740807831433103372748393270075111335270922533849234634382087598507359341004246065804443359375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (279418017323381268938849317487672539299264428146656220527755487368049852007798053288770673571641612392850749262344925168364794236999649912701362113130527515 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanH0) + ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanP6) / (13 : Rat))) = N3.frac (279418017323381268938849317487672539299264428146656220527755487368049852007798053288770673571641612392850749262344925168364794236999649912701362113130527515) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81538759071 : Int) * 549755813888 - (40769379535 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G024082P05AtanUp - q11EdgeS001G024082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((279418017323381268938849317487672539299264428146656220527755487368049852007798053288770673571641612392850749262344925168364794236999649912701362113130527515 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanH0) + ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P05AtanUp - q11EdgeS001G024082P05AtanDown)) = N3.frac (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082P05AtanSeries.lo = N3.frac (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ee80cbe18b0dfd9
  have hBridge52 : q11EdgeS001G024082P05AtanSeries.hi = N3.frac (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa8481290e91c099
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanH0) - ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanP6) / (13 : Rat))) = q11EdgeS001G024082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanH0) + ((q11EdgeS001G024082P05AtanDown * q11EdgeS001G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P05AtanUp - q11EdgeS001G024082P05AtanDown)) = q11EdgeS001G024082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a709ee4656a0d2d2 : q11EdgeS001G024082P05AtanShifted.lo = N3.frac (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4aa469cc0eb10bf5 : q11EdgeS001G024082P05AtanShifted.hi = N3.frac (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanShifted_exact : atanS q11EdgeS001G024082P05AtanReduced = q11EdgeS001G024082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082P05AtanReduced q11EdgeS001G024082P05AtanRatio q11EdgeS001G024082P05AtanIndex q11EdgeS001G024082P05AtanSeries q11EdgeS001G024082P05AtanShifted
    q11EdgeS001G024082P05AtanIndex_exact q11EdgeS001G024082P05AtanRatio_exact q11EdgeS001G024082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P05AtanSeries.lo = N3.frac (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ee80cbe18b0dfd9
  have hBridge5 : q11EdgeS001G024082P05AtanSeries.hi = N3.frac (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa8481290e91c099
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082P05AtanSeries.lo) = N3.frac (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082P05AtanSeries.hi) = N3.frac (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082P05AtanShifted.lo = N3.frac (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a709ee4656a0d2d2
  have hBridge17 : q11EdgeS001G024082P05AtanShifted.hi = N3.frac (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4aa469cc0eb10bf5
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082P05AtanSeries.lo) = q11EdgeS001G024082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082P05AtanSeries.hi) = q11EdgeS001G024082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3e3c13df94ea97c1 : q11EdgeS001G024082P05AtanPositive.lo = N3.frac (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27626bca04c6bdb4 : q11EdgeS001G024082P05AtanPositive.hi = N3.frac (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P05AtanPositive_exact : atanP q11EdgeS001G024082P05AtanMagnitude = q11EdgeS001G024082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082P05AtanMagnitude q11EdgeS001G024082P05AtanReduced q11EdgeS001G024082P05AtanShifted q11EdgeS001G024082P05AtanPositive
    q11EdgeS001G024082P05AtanReduced_exact q11EdgeS001G024082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P05AtanMagnitude = N3.frac (30824331832888045267) (2285903762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2285903762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2285903762499999999 rfl
  have hInt7 : (1 : Int) * 2285903762500000000 < (30824331832888045267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28538428070388045266 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082P05AtanShifted.lo = N3.frac (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a709ee4656a0d2d2
  have hBridge24 : q11EdgeS001G024082P05AtanShifted.hi = N3.frac (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4aa469cc0eb10bf5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (279418017326814353983990525252872345139499613113512802640459189162250309167132156559648025679999014453702677871741761206264300128804470568572298168101763867 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P05AtanShifted.hi) = N3.frac (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (279418017323380077404527687333656554554653247952890719516010334608395485726523424015698349467330926894218834223141671594953263036953018027654157154634433765 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P05AtanShifted.lo) = N3.frac (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082P05AtanPositive.lo = N3.frac (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e3c13df94ea97c1
  have hBridge46 : q11EdgeS001G024082P05AtanPositive.hi = N3.frac (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27626bca04c6bdb4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P05AtanShifted.hi) = q11EdgeS001G024082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P05AtanShifted.lo) = q11EdgeS001G024082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082P05AtanValue_exact : atanI q11EdgeS001G024082P05AtanArgument = q11EdgeS001G024082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082P05AtanArgument q11EdgeS001G024082P05AtanMagnitude q11EdgeS001G024082P05AtanPositive q11EdgeS001G024082P05AtanValue
    q11EdgeS001G024082P05AtanMagnitude_exact q11EdgeS001G024082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P05AtanArgument = N3.frac (30824331832888045267) (2285903762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2285903762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2285903762499999999 rfl
  have hInt7 : (0 : Int) * 2285903762500000000 ≤ (30824331832888045267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30824331832888045267 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P05AtanPositive.lo = N3.frac (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e3c13df94ea97c1
  have hBridge10 : q11EdgeS001G024082P05AtanPositive.hi = N3.frac (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_27626bca04c6bdb4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1645719051776 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 306001815384298609391866462575094435680513245280137027613748077696435266365630440815769234123448857100444858874559723809711485705568102971059803964795985742201263275114496 rfl
  have hInt13 : (538815828815371786126049942348544088347857969975763358705407436987489670019545694971862325375668730499924334486361373039508283522499746881069781061022154029248441643851221 : Int) * 1099511627776 < ((1645719051776 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53983243045100097968348698297950495500147499260902653641805778934156400770718595621527888212538332252244815653091505190801676699484161506692108938679214257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G024082P05AtanPositive.lo) = N3.frac (1645719051776) 1099511627776 := root129_rdn_cert (1645719051776 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1645719051778 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 306126758792621163273346198044337941531875331989476521432194985335328914551420846071280837819103225202213351519211496790148426856899725303522115776235327210190240871350271 rfl
  have hInt17 : (538815828815699304264776789286734457909367446998602216471781403261488701532876146420537828211002202172082347545608303616256686451779720225485469146823215112646417516962347 : Int) * 1099511627776 ≤ (1645719051778 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53858299636777544086868962828706989648785412551563159823358871295262752584928190366016284516883964150476323008439732210364735548152539174229797127239872789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G024082P05AtanPositive.hi) = N3.frac (1645719051778) 1099511627776 := root129_rup_cert (1645719051778 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082P05AtanValue.lo = N3.frac (3214295023) (2147483648) := rfl
  have hBridge20 : q11EdgeS001G024082P05AtanValue.hi = N3.frac (822859525889) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645719051776 : Int) * 2147483648 = (3214295023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082P05AtanPositive.lo) = q11EdgeS001G024082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645719051778 : Int) * 549755813888 = (822859525889 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082P05AtanPositive.hi) = q11EdgeS001G024082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082P05 : EV := ⟨⟨((-24324059941 : Rat) / 34359738368), ((-389184959055 : Rat) / 549755813888)⟩, ⟨((934219429149 : Rat) / 2199023255552), ((467109714575 : Rat) / 1099511627776)⟩, ⟨((3214295023 : Rat) / 2147483648), ((822859525889 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G024082P05AtU_exact : edge q11EdgeS001G024082P05U q11EdgeS001G024082Y = q11EdgeS001G024082P05 := by
  refine q11Edge082_exact q11EdgeS001G024082P05U q11EdgeS001G024082Y q11EdgeS001G024082P05LogArgument q11EdgeS001G024082P05AtanArgument q11EdgeS001G024082P05LogValue q11EdgeS001G024082P05AtanValue q11EdgeS001G024082P05
    q11EdgeS001G024082P05LogArgument_exact q11EdgeS001G024082P05AtanArgument_exact q11EdgeS001G024082P05LogValue_exact q11EdgeS001G024082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P05U = N3.frac (955554286819529403277) (626532104155745802500) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (626532104155745802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626532104155745802499 rfl
  have hInt18 : (0 : Int) * 626532104155745802500 ≤ (955554286819529403277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 955554286819529403277 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082P05LogValue.lo = N3.frac (934219429149) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082P05LogValue.hi = N3.frac (467109714575) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (934219429149 : Int) * (2199023255552 : Int) = (934219429149 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.lo) = N3.frac (934219429149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (467109714575 : Int) * (1099511627776 : Int) = (467109714575 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.hi) = N3.frac (467109714575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082P05AtanValue.lo = N3.frac (3214295023) (2147483648) := rfl
  have hBridge37 : q11EdgeS001G024082P05AtanValue.hi = N3.frac (822859525889) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((934219429149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264803826403 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1264803826403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (955554286819529403277 : Int) * (-1264803826403 : Int) * (1377758667388412883060108820480000 : Int) = (-1208588718305130538372516887322631 : Int) * 626532104155745802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1208588718305130538372516887322631) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8409171553884355975708672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (3214295023 : Int) * (8409171553884355975708672 : Int) = (1423591510579265282265625 : Int) * 250612841662298321 * 2147483648 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082P05AtanValue.lo) = N3.frac (1423591510579265282265625) (8409171553884355975708672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8409171553884355975708672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1208588718305130538372516887322631 : Int) * 8409171553884355975708672 + (1423591510579265282265625 : Int) * 1377758667388412883060108820480000) * (1377758667388412883060108820480000 : Int) = (-975347485211823714526116887322631 : Int) * 1377758667388412883060108820480000 * 8409171553884355975708672 := rfl
  have hBridge57 : ((q11EdgeS001G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P05AtanValue.lo)) = N3.frac (-975347485211823714526116887322631) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((467109714575 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632401913201 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.hi) - (1 : Rat)) = N3.frac (-632401913201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626532104155745802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (955554286819529403277 : Int) * (-632401913201 : Int) * (688879333694206441530054410240000 : Int) = (-604294359152087492042848678959677 : Int) * 626532104155745802500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.hi) - (1 : Rat))) = N3.frac (-604294359152087492042848678959677) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (822859525889 : Int) * (2152747917794395129781420032 : Int) = (364439426708734806113984375 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082P05AtanValue.hi) = N3.frac (364439426708734806113984375) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-604294359152087492042848678959677 : Int) * 2152747917794395129781420032 + (364439426708734806113984375 : Int) * 688879333694206441530054410240000) * (688879333694206441530054410240000 : Int) = (-487673742605292354086373678959677 : Int) * 688879333694206441530054410240000 * 2152747917794395129781420032 := rfl
  have hBridge77 : ((q11EdgeS001G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P05AtanValue.hi)) = N3.frac (-487673742605292354086373678959677) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377758667388412883060108820480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-778369918112 : Int) * 1377758667388412883060108820480000 ≤ (-975347485211823714526116887322631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736800164973219326278119240761344 rfl
  have hInt80 : (-975347485211823714526116887322631 : Int) * 1099511627776 < ((-778369918112 : Int)+1) * 1377758667388412883060108820480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640958502415193556781989579718655 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P05AtanValue.lo))) = N3.frac (-778369918112) 1099511627776 := root129_rdn_cert (-778369918112 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688879333694206441530054410240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-778369918110 : Int)-1) * 688879333694206441530054410240000 < (-487673742605292354086373678959677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360671695001471789927099319451647 rfl
  have hInt84 : (-487673742605292354086373678959677 : Int) * 1099511627776 ≤ (-778369918110 : Int) * 688879333694206441530054410240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328207638692734651602955090788352 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P05AtanValue.hi))) = N3.frac (-778369918110) 1099511627776 := root129_rup_cert (-778369918110 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082P05.g.lo = N3.frac (-24324059941) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-778369918112 : Int) * 34359738368 = (-24324059941 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P05AtanValue.lo))) = q11EdgeS001G024082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082P05.g.hi = N3.frac (-389184959055) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-778369918110 : Int) * 549755813888 = (-389184959055 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P05AtanValue.hi))) = q11EdgeS001G024082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082P05.l.lo = N3.frac (934219429149) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (934219429149 : Int) * 2199023255552 = (934219429149 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.lo) = q11EdgeS001G024082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082P05.l.hi = N3.frac (467109714575) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (467109714575 : Int) * 1099511627776 = (467109714575 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P05LogValue.hi) = q11EdgeS001G024082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082P05.a.lo = N3.frac (3214295023) (2147483648) := rfl
  have hInt107 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3214295023 : Int) * 2147483648 = (3214295023 : Int) * 2147483648 := rfl
  have hBridge110 : q11EdgeS001G024082P05AtanValue.lo = q11EdgeS001G024082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082P05.a.hi = N3.frac (822859525889) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (822859525889 : Int) * 549755813888 = (822859525889 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G024082P05AtanValue.hi = q11EdgeS001G024082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082P05_exact : edge (q11EdgeS001G024082X - pinnedEdge 5) q11EdgeS001G024082Y = q11EdgeS001G024082P05 := by
  rw [q11EdgeS001G024082P05U_exact]
  exact q11EdgeS001G024082P05AtU_exact

end Li2Lean.P0.Q11Data
end
