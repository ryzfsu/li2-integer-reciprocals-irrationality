/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082P07U : Rat := ((198390807377448107227 : Rat) / 157683455632490505625)
def q11EdgeS003G004082P07LogArgument : Rat := ((40533472558491884039875963652244889629529 : Rat) / 24864072180203601763338108455768156640625)
def q11EdgeS003G004082P07AtanArgument : Rat := ((198390807377448107227 : Rat) / 34271855896875000000)
theorem q11EdgeS003G004082P07U_exact : q11EdgeS003G004082X - pinnedEdge 7 = q11EdgeS003G004082P07U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157683455632490505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (36 : Int) * 1261467645059924045000) * (157683455632490505625 : Int) = (198390807377448107227 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 7) = N3.frac (198390807377448107227) (157683455632490505625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P07U = N3.frac (198390807377448107227) (157683455632490505625) := rfl
  have hInt9 : (157683455632490505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (157683455632490505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (198390807377448107227 : Int) * 157683455632490505625 = (198390807377448107227 : Int) * 157683455632490505625 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 7) = q11EdgeS003G004082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P07LogArgument_exact : q11EdgeS003G004082P07U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P07LogArgument := by
  have hBridge1 : q11EdgeS003G004082P07U = N3.frac (198390807377448107227) (157683455632490505625) := rfl
  have hInt2 : (157683455632490505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (157683455632490505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (198390807377448107227 : Int) * (198390807377448107227 : Int) * (24864072180203601763338108455768156640625 : Int) = (39358912451875718329241198027244889629529 : Int) * 157683455632490505625 * 157683455632490505625 := rfl
  have hBridge6 : (q11EdgeS003G004082P07U * q11EdgeS003G004082P07U) = N3.frac (39358912451875718329241198027244889629529) (24864072180203601763338108455768156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07U ^ 2) = (q11EdgeS003G004082P07U * q11EdgeS003G004082P07U) := pow_two q11EdgeS003G004082P07U
  have hBridge8 : (q11EdgeS003G004082P07U ^ 2) = N3.frac (39358912451875718329241198027244889629529) (24864072180203601763338108455768156640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39358912451875718329241198027244889629529 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 24864072180203601763338108455768156640625) * (24864072180203601763338108455768156640625 : Int) = (40533472558491884039875963652244889629529 : Int) * 24864072180203601763338108455768156640625 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P07U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (40533472558491884039875963652244889629529) (24864072180203601763338108455768156640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P07LogArgument = N3.frac (40533472558491884039875963652244889629529) (24864072180203601763338108455768156640625) := rfl
  have hInt23 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40533472558491884039875963652244889629529 : Int) * 24864072180203601763338108455768156640625 = (40533472558491884039875963652244889629529 : Int) * 24864072180203601763338108455768156640625 := rfl
  have hBridge26 : ((q11EdgeS003G004082P07U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P07AtanArgument_exact : q11EdgeS003G004082P07U / q11EdgeS003G004082Y = q11EdgeS003G004082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P07U = N3.frac (198390807377448107227) (157683455632490505625) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (157683455632490505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34271855896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (198390807377448107227 : Int) * 252293529011984809 * (34271855896875000000 : Int) = (198390807377448107227 : Int) * 157683455632490505625 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P07U / q11EdgeS003G004082Y) = N3.frac (198390807377448107227) (34271855896875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P07AtanArgument = N3.frac (198390807377448107227) (34271855896875000000) := rfl
  have hInt10 : (34271855896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34271855896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198390807377448107227 : Int) * 34271855896875000000 = (198390807377448107227 : Int) * 34271855896875000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P07U / q11EdgeS003G004082Y) = q11EdgeS003G004082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P07LogK : Int := 1
def q11EdgeS003G004082P07LogDown : Rat := ((896213300645 : Rat) / 1099511627776)
def q11EdgeS003G004082P07LogUp : Rat := ((448106650323 : Rat) / 549755813888)
def q11EdgeS003G004082P07LogY : Rat := ((-203298327131 : Rat) / 1995724928421)
theorem q11EdgeS003G004082P07LogK_exact : logRed q11EdgeS003G004082P07LogArgument = q11EdgeS003G004082P07LogK := by
  have hBridge1 : q11EdgeS003G004082P07LogArgument = N3.frac (40533472558491884039875963652244889629529) (24864072180203601763338108455768156640625) := rfl
  have hInt2 : (24864072180203601763338108455768156640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7399750490837316664525132762561659390556 : Int) * 40533472558491884039875963652244889629529 + (12063091728749363608150128997863079471949 : Int) * 24864072180203601763338108455768156640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P07LogArgument.num = (40533472558491884039875963652244889629529 : Int) ∧ q11EdgeS003G004082P07LogArgument.den = (24864072180203601763338108455768156640625 : Nat) := N3.canonical hInt2 (-7399750490837316664525132762561659390556) (12063091728749363608150128997863079471949) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40533472558491884039875963652244889629529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40533472558491884039875963652244889629529 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40533472558491884039875963652244889629529 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24864072180203601763338108455768156640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24864072180203601763338108455768156640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24864072180203601763338108455768156640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40533472558491884039875963652244889629529 : Int) * 1 * (24864072180203601763338108455768156640625 : Int) = (40533472558491884039875963652244889629529 : Int) * 24864072180203601763338108455768156640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P07LogArgument / pow2z (0 : Int)) = N3.frac (40533472558491884039875963652244889629529) (24864072180203601763338108455768156640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24864072180203601763338108455768156640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24864072180203601763338108455768156640624 rfl
  have hInt41 : (4 : Int) * 24864072180203601763338108455768156640625 < (40533472558491884039875963652244889629529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22144128954661245066275457133662042326086 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G004082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40533472558491884039875963652244889629529 : Int) - (Nat.log2 24864072180203601763338108455768156640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G004082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G004082P07LogDown_exact : rdn (q11EdgeS003G004082P07LogArgument / pow2z q11EdgeS003G004082P07LogK) = q11EdgeS003G004082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogArgument = N3.frac (40533472558491884039875963652244889629529) (24864072180203601763338108455768156640625) := rfl
  have hInt10 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49728144360407203526676216911536313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40533472558491884039875963652244889629529 : Int) * 1 * (49728144360407203526676216911536313281250 : Int) = (40533472558491884039875963652244889629529 : Int) * 24864072180203601763338108455768156640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P07LogArgument / pow2z q11EdgeS003G004082P07LogK) = N3.frac (40533472558491884039875963652244889629529) (49728144360407203526676216911536313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49728144360407203526676216911536313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896213300645 : Int) * 49728144360407203526676216911536313281250 ≤ (40533472558491884039875963652244889629529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9656463492279023906461289577079694791254 rfl
  have hInt18 : (40533472558491884039875963652244889629529 : Int) * 1099511627776 < ((896213300645 : Int)+1) * 49728144360407203526676216911536313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40071680868128179620214927334456618489995 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P07LogArgument / pow2z q11EdgeS003G004082P07LogK)) = N3.frac (896213300645) 1099511627776 := root129_rdn_cert (896213300645 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P07LogDown = N3.frac (896213300645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896213300645 : Int) * 1099511627776 = (896213300645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P07LogArgument / pow2z q11EdgeS003G004082P07LogK)) = q11EdgeS003G004082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P07LogUp_exact : rup (q11EdgeS003G004082P07LogArgument / pow2z q11EdgeS003G004082P07LogK) = q11EdgeS003G004082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogArgument = N3.frac (40533472558491884039875963652244889629529) (24864072180203601763338108455768156640625) := rfl
  have hInt10 : (24864072180203601763338108455768156640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49728144360407203526676216911536313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40533472558491884039875963652244889629529 : Int) * 1 * (49728144360407203526676216911536313281250 : Int) = (40533472558491884039875963652244889629529 : Int) * 24864072180203601763338108455768156640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P07LogArgument / pow2z q11EdgeS003G004082P07LogK) = N3.frac (40533472558491884039875963652244889629529) (49728144360407203526676216911536313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49728144360407203526676216911536313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896213300646 : Int)-1) * 49728144360407203526676216911536313281250 < (40533472558491884039875963652244889629529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9656463492279023906461289577079694791253 rfl
  have hInt18 : (40533472558491884039875963652244889629529 : Int) * 1099511627776 ≤ (896213300646 : Int) * 49728144360407203526676216911536313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40071680868128179620214927334456618489996 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P07LogArgument / pow2z q11EdgeS003G004082P07LogK)) = N3.frac (896213300646) 1099511627776 := root129_rup_cert (896213300646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P07LogUp = N3.frac (448106650323) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896213300646 : Int) * 549755813888 = (448106650323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P07LogArgument / pow2z q11EdgeS003G004082P07LogK)) = q11EdgeS003G004082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P07LogY_exact : logCoordinate q11EdgeS003G004082P07LogDown = q11EdgeS003G004082P07LogY := by
  have hBridge1 : q11EdgeS003G004082P07LogDown = N3.frac (896213300645) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((896213300645 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-203298327131 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P07LogDown - (1 : Rat)) = N3.frac (-203298327131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((896213300645 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1995724928421 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P07LogDown + (1 : Rat)) = N3.frac (1995724928421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-203298327131 : Int) * 1099511627776 * (1995724928421 : Int) = (-203298327131 : Int) * 1099511627776 * (1995724928421 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P07LogDown - (1 : Rat)) / (q11EdgeS003G004082P07LogDown + (1 : Rat))) = N3.frac (-203298327131) (1995724928421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P07LogDown = ((q11EdgeS003G004082P07LogDown - (1 : Rat)) / (q11EdgeS003G004082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P07LogDown = N3.frac (-203298327131) (1995724928421) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt23 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-203298327131 : Int) * 1995724928421 = (-203298327131 : Int) * 1995724928421 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P07LogDown = q11EdgeS003G004082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P07LogH0 : Rat := ((55319534109684303473799135731890186587965878711982605419837671523866873589729954298499373901346171201720782781692645389267956 : Rat) / 55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055)
def q11EdgeS003G004082P07LogH1 : Rat := ((4642613798742112703674340107982216988557025309958468013712783850241985001243704323224048007788401341 : Rat) / 13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855)
def q11EdgeS003G004082P07LogH2 : Rat := ((700212606369683334119664935664314876088098475477772380497692459426072673696 : Rat) / 3475095803992011956416779085462187270244222532238778119485816551193400708655)
def q11EdgeS003G004082P07LogH3 : Rat := ((25131474505550079912407373609488116826729662293313 : Rat) / 174499992858800218011569020951029156595032877644891)
def q11EdgeS003G004082P07LogH4 : Rat := ((4909341086384381013922900 : Rat) / 43812097889131061309085651)
def q11EdgeS003G004082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P07LogP1 : Rat := ((41330209814263090691161 : Rat) / 3982917989921005573553241)
def q11EdgeS003G004082P07LogP2 : Rat := ((1708186243291009101527658027219883572683527921 : Rat) / 15863635714436383455597183722820832417730261604081)
def q11EdgeS003G004082P07LogP3 : Rat := ((70599695837055263925300877872817164343001056917116476034255731406281 : Rat) / 63183560072582035571214165190221586731713136949795965808833028203516376521)
def q11EdgeS003G004082P07LogP4 : Rat := ((2917900241768650536719357749382984087391192664029364234909369703924616040129638042786582241 : Rat) / 251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561)
def q11EdgeS003G004082P07LogP5 : Rat := ((120597429209387325521600530288093330813074495404875648189195431437461160217548185236485006629213794386201658271801 : Rat) / 1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201)
def q11EdgeS003G004082P07LogP6 : Rat := ((4984317052284718363203004387161390406866918698348175805330146401971874675416521624867590241025275120473063406907365105691266457886250961 : Rat) / 3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441)
theorem q11EdgeS003G004082P07LogH6_exact : hsum (q11EdgeS003G004082P07LogY ^ 2) 6 0 = q11EdgeS003G004082P07LogH6 := by
  have hBridge1 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt2 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge6 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge8 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P07LogH5_exact : hsum (q11EdgeS003G004082P07LogY ^ 2) 5 1 = q11EdgeS003G004082P07LogH5 := by
  have hBridge1 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt2 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge6 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge8 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41330209814263090691161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3982917989921005573553241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH6)) = q11EdgeS003G004082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 5 0 q11EdgeS003G004082P07LogH6 q11EdgeS003G004082P07LogH5 q11EdgeS003G004082P07LogH6_exact hBridge32
theorem q11EdgeS003G004082P07LogH4_exact : hsum (q11EdgeS003G004082P07LogY ^ 2) 4 2 = q11EdgeS003G004082P07LogH4 := by
  have hBridge1 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt2 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge6 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge8 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogH4 = N3.frac (4909341086384381013922900) (43812097889131061309085651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43812097889131061309085651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41330209814263090691161 : Int) * (1 : Int) * (43812097889131061309085651 : Int) = (41330209814263090691161 : Int) * 3982917989921005573553241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH5) = N3.frac (41330209814263090691161) (43812097889131061309085651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43812097889131061309085651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43812097889131061309085651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43812097889131061309085651 + (41330209814263090691161 : Int) * 9) * (43812097889131061309085651 : Int) = (4909341086384381013922900 : Int) * 9 * 43812097889131061309085651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH5)) = N3.frac (4909341086384381013922900) (43812097889131061309085651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43812097889131061309085651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43812097889131061309085651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4909341086384381013922900 : Int) * 43812097889131061309085651 = (4909341086384381013922900 : Int) * 43812097889131061309085651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH5)) = q11EdgeS003G004082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 4 1 q11EdgeS003G004082P07LogH5 q11EdgeS003G004082P07LogH4 q11EdgeS003G004082P07LogH5_exact hBridge32
theorem q11EdgeS003G004082P07LogH3_exact : hsum (q11EdgeS003G004082P07LogY ^ 2) 3 3 = q11EdgeS003G004082P07LogH3 := by
  have hBridge1 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt2 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge6 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge8 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogH3 = N3.frac (25131474505550079912407373609488116826729662293313) (174499992858800218011569020951029156595032877644891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P07LogH4 = N3.frac (4909341086384381013922900) (43812097889131061309085651) := rfl
  have hInt19 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43812097889131061309085651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (174499992858800218011569020951029156595032877644891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41330209814263090691161 : Int) * (4909341086384381013922900 : Int) * (174499992858800218011569020951029156595032877644891 : Int) = (202904097150048767897513473626808741724965486900 : Int) * 3982917989921005573553241 * 43812097889131061309085651 := rfl
  have hBridge23 : ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH4) = N3.frac (202904097150048767897513473626808741724965486900) (174499992858800218011569020951029156595032877644891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174499992858800218011569020951029156595032877644891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174499992858800218011569020951029156595032877644891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 174499992858800218011569020951029156595032877644891 + (202904097150048767897513473626808741724965486900 : Int) * 7) * (174499992858800218011569020951029156595032877644891 : Int) = (25131474505550079912407373609488116826729662293313 : Int) * 7 * 174499992858800218011569020951029156595032877644891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH4)) = N3.frac (25131474505550079912407373609488116826729662293313) (174499992858800218011569020951029156595032877644891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174499992858800218011569020951029156595032877644891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174499992858800218011569020951029156595032877644891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25131474505550079912407373609488116826729662293313 : Int) * 174499992858800218011569020951029156595032877644891 = (25131474505550079912407373609488116826729662293313 : Int) * 174499992858800218011569020951029156595032877644891 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH4)) = q11EdgeS003G004082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 3 2 q11EdgeS003G004082P07LogH4 q11EdgeS003G004082P07LogH3 q11EdgeS003G004082P07LogH4_exact hBridge32
theorem q11EdgeS003G004082P07LogH2_exact : hsum (q11EdgeS003G004082P07LogY ^ 2) 2 4 = q11EdgeS003G004082P07LogH2 := by
  have hBridge1 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt2 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge6 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge8 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogH2 = N3.frac (700212606369683334119664935664314876088098475477772380497692459426072673696) (3475095803992011956416779085462187270244222532238778119485816551193400708655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P07LogH3 = N3.frac (25131474505550079912407373609488116826729662293313) (174499992858800218011569020951029156595032877644891) := rfl
  have hInt19 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174499992858800218011569020951029156595032877644891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (695019160798402391283355817092437454048844506447755623897163310238680141731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41330209814263090691161 : Int) * (25131474505550079912407373609488116826729662293313 : Int) * (695019160798402391283355817092437454048844506447755623897163310238680141731 : Int) = (1038689114256188567261823714375484407850793806003351320105829837478506393 : Int) * 3982917989921005573553241 * 174499992858800218011569020951029156595032877644891 := rfl
  have hBridge23 : ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH3) = N3.frac (1038689114256188567261823714375484407850793806003351320105829837478506393) (695019160798402391283355817092437454048844506447755623897163310238680141731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (695019160798402391283355817092437454048844506447755623897163310238680141731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3475095803992011956416779085462187270244222532238778119485816551193400708655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 695019160798402391283355817092437454048844506447755623897163310238680141731 + (1038689114256188567261823714375484407850793806003351320105829837478506393 : Int) * 5) * (3475095803992011956416779085462187270244222532238778119485816551193400708655 : Int) = (700212606369683334119664935664314876088098475477772380497692459426072673696 : Int) * 5 * 695019160798402391283355817092437454048844506447755623897163310238680141731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH3)) = N3.frac (700212606369683334119664935664314876088098475477772380497692459426072673696) (3475095803992011956416779085462187270244222532238778119485816551193400708655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3475095803992011956416779085462187270244222532238778119485816551193400708655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3475095803992011956416779085462187270244222532238778119485816551193400708655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (700212606369683334119664935664314876088098475477772380497692459426072673696 : Int) * 3475095803992011956416779085462187270244222532238778119485816551193400708655 = (700212606369683334119664935664314876088098475477772380497692459426072673696 : Int) * 3475095803992011956416779085462187270244222532238778119485816551193400708655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH3)) = q11EdgeS003G004082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 2 3 q11EdgeS003G004082P07LogH3 q11EdgeS003G004082P07LogH2 q11EdgeS003G004082P07LogH3_exact hBridge32
theorem q11EdgeS003G004082P07LogH1_exact : hsum (q11EdgeS003G004082P07LogY ^ 2) 1 5 = q11EdgeS003G004082P07LogH1 := by
  have hBridge1 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt2 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge6 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge8 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogH1 = N3.frac (4642613798742112703674340107982216988557025309958468013712783850241985001243704323224048007788401341) (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P07LogH2 = N3.frac (700212606369683334119664935664314876088098475477772380497692459426072673696) (3475095803992011956416779085462187270244222532238778119485816551193400708655) := rfl
  have hInt19 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3475095803992011956416779085462187270244222532238778119485816551193400708655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41330209814263090691161 : Int) * (700212606369683334119664935664314876088098475477772380497692459426072673696 : Int) * (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 : Int) = (28939933935851024466474261993835190842688182739223418279143548636203039812183662261650495864401056 : Int) * 3982917989921005573553241 * 3475095803992011956416779085462187270244222532238778119485816551193400708655 := rfl
  have hBridge23 : ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH2) = N3.frac (28939933935851024466474261993835190842688182739223418279143548636203039812183662261650495864401056) (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 + (28939933935851024466474261993835190842688182739223418279143548636203039812183662261650495864401056 : Int) * 3) * (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 : Int) = (4642613798742112703674340107982216988557025309958468013712783850241985001243704323224048007788401341 : Int) * 3 * 13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH2)) = N3.frac (4642613798742112703674340107982216988557025309958468013712783850241985001243704323224048007788401341) (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4642613798742112703674340107982216988557025309958468013712783850241985001243704323224048007788401341 : Int) * 13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 = (4642613798742112703674340107982216988557025309958468013712783850241985001243704323224048007788401341 : Int) * 13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH2)) = q11EdgeS003G004082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 1 4 q11EdgeS003G004082P07LogH2 q11EdgeS003G004082P07LogH1 q11EdgeS003G004082P07LogH2_exact hBridge32
theorem q11EdgeS003G004082P07LogH0_exact : hsum (q11EdgeS003G004082P07LogY ^ 2) 0 6 = q11EdgeS003G004082P07LogH0 := by
  have hBridge1 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt2 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge6 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge8 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P07LogH0 = N3.frac (55319534109684303473799135731890186587965878711982605419837671523866873589729954298499373901346171201720782781692645389267956) (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P07LogH1 = N3.frac (4642613798742112703674340107982216988557025309958468013712783850241985001243704323224048007788401341) (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855) := rfl
  have hInt19 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (41330209814263090691161 : Int) * (4642613798742112703674340107982216988557025309958468013712783850241985001243704323224048007788401341 : Int) * (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 : Int) = (191880202388604515793599943574507484841206718004908410449616329270464401902144913176506578707300272073394256193842949246901 : Int) * 3982917989921005573553241 * 13841021594418785037623597537965145393143011381657733786300920904817345884294561982887192535772000855 := rfl
  have hBridge23 : ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH1) = N3.frac (191880202388604515793599943574507484841206718004908410449616329270464401902144913176506578707300272073394256193842949246901) (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 + (191880202388604515793599943574507484841206718004908410449616329270464401902144913176506578707300272073394256193842949246901 : Int) * 1) * (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 : Int) = (55319534109684303473799135731890186587965878711982605419837671523866873589729954298499373901346171201720782781692645389267956 : Int) * 1 * 55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH1)) = N3.frac (55319534109684303473799135731890186587965878711982605419837671523866873589729954298499373901346171201720782781692645389267956) (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55319534109684303473799135731890186587965878711982605419837671523866873589729954298499373901346171201720782781692645389267956 : Int) * 55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 = (55319534109684303473799135731890186587965878711982605419837671523866873589729954298499373901346171201720782781692645389267956 : Int) * 55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P07LogY ^ 2) * q11EdgeS003G004082P07LogH1)) = q11EdgeS003G004082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 0 5 q11EdgeS003G004082P07LogH1 q11EdgeS003G004082P07LogH0 q11EdgeS003G004082P07LogH1_exact hBridge32
theorem q11EdgeS003G004082P07LogP0_exact : (q11EdgeS003G004082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P07LogP0 := by
  have hBridge1 : q11EdgeS003G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P07LogP1_exact : (q11EdgeS003G004082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P07LogP1 := by
  have hBridge1 : q11EdgeS003G004082P07LogP1 = N3.frac (41330209814263090691161) (3982917989921005573553241) := rfl
  have hBridge2 : q11EdgeS003G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt4 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge8 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge10 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (41330209814263090691161 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1 * 3982917989921005573553241 := rfl
  have hBridge15 : (q11EdgeS003G004082P07LogP0 * (q11EdgeS003G004082P07LogY ^ 2)) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41330209814263090691161 : Int) * 3982917989921005573553241 = (41330209814263090691161 : Int) * 3982917989921005573553241 := rfl
  have hBridge19 : (q11EdgeS003G004082P07LogP0 * (q11EdgeS003G004082P07LogY ^ 2)) = q11EdgeS003G004082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 0 q11EdgeS003G004082P07LogP0 q11EdgeS003G004082P07LogP1 q11EdgeS003G004082P07LogP0_exact hBridge19
theorem q11EdgeS003G004082P07LogP2_exact : (q11EdgeS003G004082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P07LogP2 := by
  have hBridge1 : q11EdgeS003G004082P07LogP2 = N3.frac (1708186243291009101527658027219883572683527921) (15863635714436383455597183722820832417730261604081) := rfl
  have hBridge2 : q11EdgeS003G004082P07LogP1 = N3.frac (41330209814263090691161) (3982917989921005573553241) := rfl
  have hBridge3 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt4 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge8 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge10 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge9.trans hBridge8
  have hInt11 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15863635714436383455597183722820832417730261604081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41330209814263090691161 : Int) * (41330209814263090691161 : Int) * (15863635714436383455597183722820832417730261604081 : Int) = (1708186243291009101527658027219883572683527921 : Int) * 3982917989921005573553241 * 3982917989921005573553241 := rfl
  have hBridge15 : (q11EdgeS003G004082P07LogP1 * (q11EdgeS003G004082P07LogY ^ 2)) = N3.frac (1708186243291009101527658027219883572683527921) (15863635714436383455597183722820832417730261604081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15863635714436383455597183722820832417730261604081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15863635714436383455597183722820832417730261604081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1708186243291009101527658027219883572683527921 : Int) * 15863635714436383455597183722820832417730261604081 = (1708186243291009101527658027219883572683527921 : Int) * 15863635714436383455597183722820832417730261604081 := rfl
  have hBridge19 : (q11EdgeS003G004082P07LogP1 * (q11EdgeS003G004082P07LogY ^ 2)) = q11EdgeS003G004082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 1 q11EdgeS003G004082P07LogP1 q11EdgeS003G004082P07LogP2 q11EdgeS003G004082P07LogP1_exact hBridge19
theorem q11EdgeS003G004082P07LogP3_exact : (q11EdgeS003G004082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P07LogP3 := by
  have hBridge1 : q11EdgeS003G004082P07LogP3 = N3.frac (70599695837055263925300877872817164343001056917116476034255731406281) (63183560072582035571214165190221586731713136949795965808833028203516376521) := rfl
  have hBridge2 : q11EdgeS003G004082P07LogP2 = N3.frac (1708186243291009101527658027219883572683527921) (15863635714436383455597183722820832417730261604081) := rfl
  have hBridge3 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt4 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge8 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge10 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge9.trans hBridge8
  have hInt11 : (15863635714436383455597183722820832417730261604081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63183560072582035571214165190221586731713136949795965808833028203516376521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1708186243291009101527658027219883572683527921 : Int) * (41330209814263090691161 : Int) * (63183560072582035571214165190221586731713136949795965808833028203516376521 : Int) = (70599695837055263925300877872817164343001056917116476034255731406281 : Int) * 15863635714436383455597183722820832417730261604081 * 3982917989921005573553241 := rfl
  have hBridge15 : (q11EdgeS003G004082P07LogP2 * (q11EdgeS003G004082P07LogY ^ 2)) = N3.frac (70599695837055263925300877872817164343001056917116476034255731406281) (63183560072582035571214165190221586731713136949795965808833028203516376521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63183560072582035571214165190221586731713136949795965808833028203516376521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63183560072582035571214165190221586731713136949795965808833028203516376521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70599695837055263925300877872817164343001056917116476034255731406281 : Int) * 63183560072582035571214165190221586731713136949795965808833028203516376521 = (70599695837055263925300877872817164343001056917116476034255731406281 : Int) * 63183560072582035571214165190221586731713136949795965808833028203516376521 := rfl
  have hBridge19 : (q11EdgeS003G004082P07LogP2 * (q11EdgeS003G004082P07LogY ^ 2)) = q11EdgeS003G004082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 2 q11EdgeS003G004082P07LogP2 q11EdgeS003G004082P07LogP3 q11EdgeS003G004082P07LogP2_exact hBridge19
theorem q11EdgeS003G004082P07LogP4_exact : (q11EdgeS003G004082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P07LogP4 := by
  have hBridge1 : q11EdgeS003G004082P07LogP4 = N3.frac (2917900241768650536719357749382984087391192664029364234909369703924616040129638042786582241) (251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561) := rfl
  have hBridge2 : q11EdgeS003G004082P07LogP3 = N3.frac (70599695837055263925300877872817164343001056917116476034255731406281) (63183560072582035571214165190221586731713136949795965808833028203516376521) := rfl
  have hBridge3 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt4 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge8 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge10 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge9.trans hBridge8
  have hInt11 : (63183560072582035571214165190221586731713136949795965808833028203516376521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70599695837055263925300877872817164343001056917116476034255731406281 : Int) * (41330209814263090691161 : Int) * (251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561 : Int) = (2917900241768650536719357749382984087391192664029364234909369703924616040129638042786582241 : Int) * 63183560072582035571214165190221586731713136949795965808833028203516376521 * 3982917989921005573553241 := rfl
  have hBridge15 : (q11EdgeS003G004082P07LogP3 * (q11EdgeS003G004082P07LogY ^ 2)) = N3.frac (2917900241768650536719357749382984087391192664029364234909369703924616040129638042786582241) (251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2917900241768650536719357749382984087391192664029364234909369703924616040129638042786582241 : Int) * 251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561 = (2917900241768650536719357749382984087391192664029364234909369703924616040129638042786582241 : Int) * 251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561 := rfl
  have hBridge19 : (q11EdgeS003G004082P07LogP3 * (q11EdgeS003G004082P07LogY ^ 2)) = q11EdgeS003G004082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 3 q11EdgeS003G004082P07LogP3 q11EdgeS003G004082P07LogP4 q11EdgeS003G004082P07LogP3_exact hBridge19
theorem q11EdgeS003G004082P07LogP5_exact : (q11EdgeS003G004082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P07LogP5 := by
  have hBridge1 : q11EdgeS003G004082P07LogP5 = N3.frac (120597429209387325521600530288093330813074495404875648189195431437461160217548185236485006629213794386201658271801) (1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201) := rfl
  have hBridge2 : q11EdgeS003G004082P07LogP4 = N3.frac (2917900241768650536719357749382984087391192664029364234909369703924616040129638042786582241) (251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561) := rfl
  have hBridge3 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt4 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge8 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge10 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge9.trans hBridge8
  have hInt11 : (251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2917900241768650536719357749382984087391192664029364234909369703924616040129638042786582241 : Int) * (41330209814263090691161 : Int) * (1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201 : Int) = (120597429209387325521600530288093330813074495404875648189195431437461160217548185236485006629213794386201658271801 : Int) * 251654938080341546138610864326639007148054752393776977932744016451224470623537490597948955195854561 * 3982917989921005573553241 := rfl
  have hBridge15 : (q11EdgeS003G004082P07LogP4 * (q11EdgeS003G004082P07LogY ^ 2)) = N3.frac (120597429209387325521600530288093330813074495404875648189195431437461160217548185236485006629213794386201658271801) (1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120597429209387325521600530288093330813074495404875648189195431437461160217548185236485006629213794386201658271801 : Int) * 1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201 = (120597429209387325521600530288093330813074495404875648189195431437461160217548185236485006629213794386201658271801 : Int) * 1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201 := rfl
  have hBridge19 : (q11EdgeS003G004082P07LogP4 * (q11EdgeS003G004082P07LogY ^ 2)) = q11EdgeS003G004082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 4 q11EdgeS003G004082P07LogP4 q11EdgeS003G004082P07LogP5 q11EdgeS003G004082P07LogP4_exact hBridge19
theorem q11EdgeS003G004082P07LogP6_exact : (q11EdgeS003G004082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P07LogP6 := by
  have hBridge1 : q11EdgeS003G004082P07LogP6 = N3.frac (4984317052284718363203004387161390406866918698348175805330146401971874675416521624867590241025275120473063406907365105691266457886250961) (3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441) := rfl
  have hBridge2 : q11EdgeS003G004082P07LogP5 = N3.frac (120597429209387325521600530288093330813074495404875648189195431437461160217548185236485006629213794386201658271801) (1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201) := rfl
  have hBridge3 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hInt4 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge8 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge10 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge9.trans hBridge8
  have hInt11 : (1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120597429209387325521600530288093330813074495404875648189195431437461160217548185236485006629213794386201658271801 : Int) * (41330209814263090691161 : Int) * (3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441 : Int) = (4984317052284718363203004387161390406866918698348175805330146401971874675416521624867590241025275120473063406907365105691266457886250961 : Int) * 1002320980132649071963737014333012347329539490799594491079782821719934712505960170642233951320706744175407064099978226182201 * 3982917989921005573553241 := rfl
  have hBridge15 : (q11EdgeS003G004082P07LogP5 * (q11EdgeS003G004082P07LogY ^ 2)) = N3.frac (4984317052284718363203004387161390406866918698348175805330146401971874675416521624867590241025275120473063406907365105691266457886250961) (3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4984317052284718363203004387161390406866918698348175805330146401971874675416521624867590241025275120473063406907365105691266457886250961 : Int) * 3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441 = (4984317052284718363203004387161390406866918698348175805330146401971874675416521624867590241025275120473063406907365105691266457886250961 : Int) * 3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441 := rfl
  have hBridge19 : (q11EdgeS003G004082P07LogP5 * (q11EdgeS003G004082P07LogY ^ 2)) = q11EdgeS003G004082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07LogY ^ 2) 5 q11EdgeS003G004082P07LogP5 q11EdgeS003G004082P07LogP6 q11EdgeS003G004082P07LogP5_exact hBridge19
def q11EdgeS003G004082P07LogPositive : QI := ⟨((268667996391 : Rat) / 549755813888), ((537335992785 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082P07LogPositive_exact : logPos q11EdgeS003G004082P07LogArgument q11EdgeS003G004082P07LogK = q11EdgeS003G004082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P07LogArgument q11EdgeS003G004082P07LogK q11EdgeS003G004082P07LogDown q11EdgeS003G004082P07LogUp q11EdgeS003G004082P07LogY q11EdgeS003G004082P07LogH0 q11EdgeS003G004082P07LogP6 q11EdgeS003G004082P07LogPositive
    q11EdgeS003G004082P07LogDown_exact q11EdgeS003G004082P07LogUp_exact q11EdgeS003G004082P07LogY_exact q11EdgeS003G004082P07LogH0_exact q11EdgeS003G004082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P07LogDown = N3.frac (896213300645) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P07LogUp = N3.frac (448106650323) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G004082P07LogY = N3.frac (-203298327131) (1995724928421) := rfl
  have hBridge7 : q11EdgeS003G004082P07LogH0 = N3.frac (55319534109684303473799135731890186587965878711982605419837671523866873589729954298499373901346171201720782781692645389267956) (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055) := rfl
  have hBridge8 : q11EdgeS003G004082P07LogP6 = N3.frac (4984317052284718363203004387161390406866918698348175805330146401971874675416521624867590241025275120473063406907365105691266457886250961) (3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (896213300645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896213300644 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1995724928421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1995724928420 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-203298327131 : Int) * 1 < (0 : Int) * 1995724928421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203298327130 rfl
  have hBridge16 : q11EdgeS003G004082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082P07LogY) = N3.frac (203298327131) (1995724928421) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-203298327131) (1995724928421))
  have hInt18 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-203298327131 : Int) * (55319534109684303473799135731890186587965878711982605419837671523866873589729954298499373901346171201720782781692645389267956 : Int) * (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 : Int) = (-11246368742165112362752296383406882261928915918254508646223852542376410941139144530926005337794557634241763088073943580244175755503714236 : Int) * 1995724928421 * 55127653907295698958005535788315679103124671993977697009388055194596409187827809385322867322638870929647388525498802440021055 := rfl
  have hBridge22 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0) = N3.frac (-11246368742165112362752296383406882261928915918254508646223852542376410941139144530926005337794557634241763088073943580244175755503714236) (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11246368742165112362752296383406882261928915918254508646223852542376410941139144530926005337794557634241763088073943580244175755503714236 : Int) * (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 : Int) = (-22492737484330224725504592766813764523857831836509017292447705084752821882278289061852010675589115268483526176147887160488351511007428472 : Int) * 1 * 110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) = N3.frac (-22492737484330224725504592766813764523857831836509017292447705084752821882278289061852010675589115268483526176147887160488351511007428472) (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7967257747459953086621011479750669778841408463667783771396808398847364830135686563924083696076739969118446098458595372059270928987703197074693913263067423956661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203298327131 : Int) * (4984317052284718363203004387161390406866918698348175805330146401971874675416521624867590241025275120473063406907365105691266457886250961 : Int) * (7967257747459953086621011479750669778841408463667783771396808398847364830135686563924083696076739969118446098458595372059270928987703197074693913263067423956661 : Int) = (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891 : Int) * 1995724928421 * 3992162263445582804140040845953552464067314028306532515025917544695545108618727476853763801020831568672311542148333687003393709555986688237440063441 := rfl
  have hBridge32 : ((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) = N3.frac (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891) (7967257747459953086621011479750669778841408463667783771396808398847364830135686563924083696076739969118446098458595372059270928987703197074693913263067423956661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1995724928421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-203298327131 : Int) * (-203298327131 : Int) * (3982917989921005573553241 : Int) = (41330209814263090691161 : Int) * 1995724928421 * 1995724928421 := rfl
  have hBridge37 : (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) = N3.frac (41330209814263090691161) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082P07LogY ^ 2) = (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogY) := pow_two q11EdgeS003G004082P07LogY
  have hBridge39 : (q11EdgeS003G004082P07LogY ^ 2) = N3.frac (41330209814263090691161) (3982917989921005573553241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3982917989921005573553241 - (41330209814263090691161 : Int) * 1) * (3982917989921005573553241 : Int) = (3941587780106742482862080 : Int) * 1 * 3982917989921005573553241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2)) = N3.frac (3941587780106742482862080) (3982917989921005573553241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7967257747459953086621011479750669778841408463667783771396808398847364830135686563924083696076739969118446098458595372059270928987703197074693913263067423956661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3982917989921005573553241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7884582574338107342601002897528550828107210189626827464392896649703129435805204726896659350083323974265027068222963575539524895378164694206913740807775904071680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3941587780106742482862080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891 : Int) * 3982917989921005573553241 * (7884582574338107342601002897528550828107210189626827464392896649703129435805204726896659350083323974265027068222963575539524895378164694206913740807775904071680 : Int) = (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891 : Int) * 7967257747459953086621011479750669778841408463667783771396808398847364830135686563924083696076739969118446098458595372059270928987703197074693913263067423956661 * (3941587780106742482862080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))) = N3.frac (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891) (7884582574338107342601002897528550828107210189626827464392896649703129435805204726896659350083323974265027068222963575539524895378164694206913740807775904071680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7884582574338107342601002897528550828107210189626827464392896649703129435805204726896659350083323974265027068222963575539524895378164694206913740807775904071680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891 : Int) * (3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840 : Int) = (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891 : Int) * 1 * 7884582574338107342601002897528550828107210189626827464392896649703129435805204726896659350083323974265027068222963575539524895378164694206913740807775904071680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2)))) = N3.frac (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891) (3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G004082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G004082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G004082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448106650323 : Int) * 1099511627776 - (896213300645 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G004082P07LogUp - q11EdgeS003G004082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896213300645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (896213300645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (896213300645 : Int) = (1 : Int) * 1099511627776 * (896213300645 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082P07LogUp - q11EdgeS003G004082P07LogDown) / q11EdgeS003G004082P07LogDown) = N3.frac (1) (896213300645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (43365204158859590384305515936407029554589656042947551054160931573367211896928625997931626425458281858457648875226299665467386924579905818138025574442767472394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22492737484330224725504592766813764523857831836509017292447705084752821882278289061852010675589115268483526176147887160488351511007428472 : Int) * 3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840 - (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891 : Int) * 110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155) * (43365204158859590384305515936407029554589656042947551054160931573367211896928625997931626425458281858457648875226299665467386924579905818138025574442767472394240 : Int) = (-8865709920949634927319334064238206404720244431111092768871057553886307039756381897732021639504879498670210439337946486620488554502115361275340860124025096465977 : Int) * 110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 * 3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) = N3.frac (-8865709920949634927319334064238206404720244431111092768871057553886307039756381897732021639504879498670210439337946486620488554502115361275340860124025096465977) (43365204158859590384305515936407029554589656042947551054160931573367211896928625997931626425458281858457648875226299665467386924579905818138025574442767472394240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (43365204158859590384305515936407029554589656042947551054160931573367211896928625997931626425458281858457648875226299665467386924579905818138025574442767472394240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4135628143201788938932944863930418925723043064398532014289944798790665807431089973252451555772617517324223411104803053423632328470221120656778867191578624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8865709920949634927319334064238206404720244431111092768871057553886307039756381897732021639504879498670210439337946486620488554502115361275340860124025096465977 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 43365204158859590384305515936407029554589656042947551054160931573367211896928625997931626425458281858457648875226299665467386924579905818138025574442767472394240) * (4135628143201788938932944863930418925723043064398532014289944798790665807431089973252451555772617517324223411104803053423632328470221120656778867191578624000000000000000000000 : Int) = (2021099002472906572740665352356454422463559186117794969335793471154278406736775777454116253518247961042228636666736696830950400001088962806604368557631922675574579613759586583 : Int) * 43365204158859590384305515936407029554589656042947551054160931573367211896928625997931626425458281858457648875226299665467386924579905818138025574442767472394240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) + ((q11EdgeS003G004082P07LogK : Rat) * L2.lo)) = N3.frac (2021099002472906572740665352356454422463559186117794969335793471154278406736775777454116253518247961042228636666736696830950400001088962806604368557631922675574579613759586583) (4135628143201788938932944863930418925723043064398532014289944798790665807431089973252451555772617517324223411104803053423632328470221120656778867191578624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2891013610590639358953701062427135303639310402863170070277395438224480793128575066528775095030552123897176591681753311031159128305327054542535038296184498159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22492737484330224725504592766813764523857831836509017292447705084752821882278289061852010675589115268483526176147887160488351511007428472 : Int) * 3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840 + (1013303318620000304754647258863164523428036026318768154209107476684200801224162456974467025379619518281208279971158876270077478245046682656541122891 : Int) * 110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155) * (2891013610590639358953701062427135303639310402863170070277395438224480793128575066528775095030552123897176591681753311031159128305327054542535038296184498159616 : Int) = (-591047328061822816953979603835573611001683654106378398419469643632913778351288632007006004363429414940790587329050660297408203948278243783596655540372079450825 : Int) * 110019633148155369772646762196058062486235491492620242707131402218248315952361281629996711395447940598902792191820674232932240135607904155 * 3942291287169053671300501448764275414053605094813413732196448324851564717902602363448329675041661987132513534111481787769762447689082347103456870403887952035840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) = N3.frac (-591047328061822816953979603835573611001683654106378398419469643632913778351288632007006004363429414940790587329050660297408203948278243783596655540372079450825) (2891013610590639358953701062427135303639310402863170070277395438224480793128575066528775095030552123897176591681753311031159128305327054542535038296184498159616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2891013610590639358953701062427135303639310402863170070277395438224480793128575066528775095030552123897176591681753311031159128305327054542535038296184498159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896213300645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14455068052953196794768505312135676518196552014315850351386977191122403965642875332643875475152760619485882958408766555155795641526635272712675191480922490798080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-591047328061822816953979603835573611001683654106378398419469643632913778351288632007006004363429414940790587329050660297408203948278243783596655540372079450825 : Int) * 896213300645 + (1 : Int) * 2891013610590639358953701062427135303639310402863170070277395438224480793128575066528775095030552123897176591681753311031159128305327054542535038296184498159616) * (14455068052953196794768505312135676518196552014315850351386977191122403965642875332643875475152760619485882958408766555155795641526635272712675191480922490798080 : Int) = (-2955236640292985035979225128779137651202812433100578724517946313771192059636908282290476488425702374611161489497977759438718324760199065913048295611626284746221 : Int) * 2891013610590639358953701062427135303639310402863170070277395438224480793128575066528775095030552123897176591681753311031159128305327054542535038296184498159616 * 896213300645 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) + ((q11EdgeS003G004082P07LogUp - q11EdgeS003G004082P07LogDown) / q11EdgeS003G004082P07LogDown)) = N3.frac (-2955236640292985035979225128779137651202812433100578724517946313771192059636908282290476488425702374611161489497977759438718324760199065913048295611626284746221) (14455068052953196794768505312135676518196552014315850351386977191122403965642875332643875475152760619485882958408766555155795641526635272712675191480922490798080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14455068052953196794768505312135676518196552014315850351386977191122403965642875332643875475152760619485882958408766555155795641526635272712675191480922490798080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1378542714400596312977648287976806308574347688132844004763314932930221935810363324417483851924205839108074470368267684474544109490073706885592955730526208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2955236640292985035979225128779137651202812433100578724517946313771192059636908282290476488425702374611161489497977759438718324760199065913048295611626284746221 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14455068052953196794768505312135676518196552014315850351386977191122403965642875332643875475152760619485882958408766555155795641526635272712675191480922490798080) * (1378542714400596312977648287976806308574347688132844004763314932930221935810363324417483851924205839108074470368267684474544109490073706885592955730526208000000000000000000000 : Int) = (673699667493215708529351012140428815408948358509454517445065117413405251761246743476588994109350990957031788714220443608757581564972021288574319962202728829704441372719398819 : Int) * 14455068052953196794768505312135676518196552014315850351386977191122403965642875332643875475152760619485882958408766555155795641526635272712675191480922490798080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) + ((q11EdgeS003G004082P07LogUp - q11EdgeS003G004082P07LogDown) / q11EdgeS003G004082P07LogDown)) + ((q11EdgeS003G004082P07LogK : Rat) * L2.hi)) = N3.frac (673699667493215708529351012140428815408948358509454517445065117413405251761246743476588994109350990957031788714220443608757581564972021288574319962202728829704441372719398819) (1378542714400596312977648287976806308574347688132844004763314932930221935810363324417483851924205839108074470368267684474544109490073706885592955730526208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4135628143201788938932944863930418925723043064398532014289944798790665807431089973252451555772617517324223411104803053423632328470221120656778867191578624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (537335992782 : Int) * 4135628143201788938932944863930418925723043064398532014289944798790665807431089973252451555772617517324223411104803053423632328470221120656778867191578624000000000000000000000 ≤ (2021099002472906572740665352356454422463559186117794969335793471154278406736775777454116253518247961042228636666736696830950400001088962806604368557631922675574579613759586583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 922831472098010891810243400308678588169729212324585751234307987073775600531400820947625842958170993039072206619233763219048476902210275410280452032079219211708410999139729408 rfl
  have hInt115 : (2021099002472906572740665352356454422463559186117794969335793471154278406736775777454116253518247961042228636666736696830950400001088962806604368557631922675574579613759586583 : Int) * 1099511627776 < ((537335992782 : Int)+1) * 4135628143201788938932944863930418925723043064398532014289944798790665807431089973252451555772617517324223411104803053423632328470221120656778867191578624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3212796671103778047122701463621740337553313852073946263055636811716890206899689152304825712814446524285151204485569290204583851568010845246498415159499404788291589000860270591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) + ((q11EdgeS003G004082P07LogK : Rat) * L2.lo))) = N3.frac (537335992782) 1099511627776 := root129_rdn_cert (537335992782 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1378542714400596312977648287976806308574347688132844004763314932930221935810363324417483851924205839108074470368267684474544109490073706885592955730526208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((537335992785 : Int)-1) * 1378542714400596312977648287976806308574347688132844004763314932930221935810363324417483851924205839108074470368267684474544109490073706885592955730526208000000000000000000000 < (673699667493215708529351012140428815408948358509454517445065117413405251761246743476588994109350990957031788714220443608757581564972021288574319962202728829704441372719398819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20963806345272409800876145476874102996608984961881476616593011039599353512120200317390132177709476611319703767841746835525348192167998014511219646570762695466115170821996543 rfl
  have hInt119 : (673699667493215708529351012140428815408948358509454517445065117413405251761246743476588994109350990957031788714220443608757581564972021288574319962202728829704441372719398819 : Int) * 1099511627776 ≤ (537335992785 : Int) * 1378542714400596312977648287976806308574347688132844004763314932930221935810363324417483851924205839108074470368267684474544109490073706885592955730526208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1357578908055323903176772142499932205577738703170962528146721921890622582298243124100093719746496362496754766600425937639018761297905708871081736083955445304533884829178003456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) + ((q11EdgeS003G004082P07LogUp - q11EdgeS003G004082P07LogDown) / q11EdgeS003G004082P07LogDown)) + ((q11EdgeS003G004082P07LogK : Rat) * L2.hi))) = N3.frac (537335992785) 1099511627776 := root129_rup_cert (537335992785 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082P07LogPositive.lo = N3.frac (268667996391) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G004082P07LogPositive.hi = N3.frac (537335992785) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (537335992782 : Int) * 549755813888 = (268667996391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) + ((q11EdgeS003G004082P07LogK : Rat) * L2.lo))) = q11EdgeS003G004082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (537335992785 : Int) * 1099511627776 = (537335992785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082P07LogY * q11EdgeS003G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P07LogY) * q11EdgeS003G004082P07LogP6) / ((1 : Rat) - (q11EdgeS003G004082P07LogY ^ 2))))) + ((q11EdgeS003G004082P07LogUp - q11EdgeS003G004082P07LogDown) / q11EdgeS003G004082P07LogDown)) + ((q11EdgeS003G004082P07LogK : Rat) * L2.hi))) = q11EdgeS003G004082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082P07LogValue : QI := ⟨((268667996391 : Rat) / 549755813888), ((537335992785 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082P07LogValue_exact : logI q11EdgeS003G004082P07LogArgument = q11EdgeS003G004082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P07LogArgument q11EdgeS003G004082P07LogK q11EdgeS003G004082P07LogPositive q11EdgeS003G004082P07LogValue q11EdgeS003G004082P07LogK_exact q11EdgeS003G004082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P07LogArgument = N3.frac (40533472558491884039875963652244889629529) (24864072180203601763338108455768156640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24864072180203601763338108455768156640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24864072180203601763338108455768156640624 rfl
  have hInt7 : (0 : Int) * 24864072180203601763338108455768156640625 < (40533472558491884039875963652244889629529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40533472558491884039875963652244889629528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P07LogPositive.lo = N3.frac (268667996391) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G004082P07LogPositive.hi = N3.frac (537335992785) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G004082P07LogValue.lo = N3.frac (268667996391) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G004082P07LogValue.hi = N3.frac (537335992785) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (268667996391 : Int) * 549755813888 = (268667996391 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G004082P07LogPositive.lo = q11EdgeS003G004082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (537335992785 : Int) * 1099511627776 = (537335992785 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G004082P07LogPositive.hi = q11EdgeS003G004082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P07AtanMagnitude : Rat := ((198390807377448107227 : Rat) / 34271855896875000000)
def q11EdgeS003G004082P07AtanReduced : Rat := ((34271855896875000000 : Rat) / 198390807377448107227)
def q11EdgeS003G004082P07AtanRatio : Rat := ((-61303383789948107227 : Rat) / 827835085406667428908)
def q11EdgeS003G004082P07AtanDown : Rat := ((-81421752337 : Rat) / 1099511627776)
def q11EdgeS003G004082P07AtanUp : Rat := ((-5088859521 : Rat) / 68719476736)
def q11EdgeS003G004082P07AtanIndex : Nat := 1
theorem q11EdgeS003G004082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P07AtanArgument = q11EdgeS003G004082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P07AtanArgument = N3.frac (198390807377448107227) (34271855896875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34271855896875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34271855896874999999 rfl
  have hInt5 : (0 : Int) * 34271855896875000000 ≤ (198390807377448107227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198390807377448107227 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P07AtanMagnitude = N3.frac (198390807377448107227) (34271855896875000000) := rfl
  have hInt8 : (34271855896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34271855896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198390807377448107227 : Int) * 34271855896875000000 = (198390807377448107227 : Int) * 34271855896875000000 := rfl
  have hBridge11 : q11EdgeS003G004082P07AtanArgument = q11EdgeS003G004082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P07AtanMagnitude = q11EdgeS003G004082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P07AtanMagnitude = N3.frac (198390807377448107227) (34271855896875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34271855896875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34271855896874999999 rfl
  have hInt5 : (1 : Int) * 34271855896875000000 < (198390807377448107227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164118951480573107226 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34271855896875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34271855896875000000 * (198390807377448107227 : Int) = (34271855896875000000 : Int) * 1 * (198390807377448107227 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P07AtanMagnitude) = N3.frac (34271855896875000000) (198390807377448107227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P07AtanReduced = N3.frac (34271855896875000000) (198390807377448107227) := rfl
  have hInt14 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34271855896875000000 : Int) * 198390807377448107227 = (34271855896875000000 : Int) * 198390807377448107227 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P07AtanMagnitude) = q11EdgeS003G004082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P07AtanIndex_exact : atIdx q11EdgeS003G004082P07AtanReduced = q11EdgeS003G004082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P07AtanReduced = N3.frac (34271855896875000000) (198390807377448107227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (198390807377448107227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198390807377448107226 rfl
  have hInt12 : (1 : Int) * 198390807377448107227 ≤ (34271855896875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75784039797551892773 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G004082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (198390807377448107227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198390807377448107226 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (34271855896875000000 : Int) * 8 < (3 : Int) * 198390807377448107227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320997574957344321680 rfl
  have hBridge25 : q11EdgeS003G004082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G004082P07AtanIndex]
theorem q11EdgeS003G004082P07AtanRatio_exact : (q11EdgeS003G004082P07AtanReduced - (q11EdgeS003G004082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P07AtanReduced * ((q11EdgeS003G004082P07AtanIndex : Rat) / 4)) = q11EdgeS003G004082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P07AtanReduced = N3.frac (34271855896875000000) (198390807377448107227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G004082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G004082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G004082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (793563229509792428908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34271855896875000000 : Int) * 4 - (1 : Int) * 198390807377448107227) * (793563229509792428908 : Int) = (-61303383789948107227 : Int) * 198390807377448107227 * 4 := rfl
  have hBridge16 : (q11EdgeS003G004082P07AtanReduced - ((q11EdgeS003G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-61303383789948107227) (793563229509792428908) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34271855896875000000 : Int) * (1 : Int) * (198390807377448107227 : Int) = (8567963974218750000 : Int) * 198390807377448107227 * 4 := rfl
  have hBridge22 : (q11EdgeS003G004082P07AtanReduced * ((q11EdgeS003G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (8567963974218750000) (198390807377448107227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 198390807377448107227 + (8567963974218750000 : Int) * 1) * (198390807377448107227 : Int) = (206958771351666857227 : Int) * 1 * 198390807377448107227 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P07AtanReduced * ((q11EdgeS003G004082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (206958771351666857227) (198390807377448107227) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (793563229509792428908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198390807377448107227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (827835085406667428908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206958771351666857227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-61303383789948107227 : Int) * 198390807377448107227 * (827835085406667428908 : Int) = (-61303383789948107227 : Int) * 793563229509792428908 * (206958771351666857227 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P07AtanReduced - ((q11EdgeS003G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P07AtanReduced * ((q11EdgeS003G004082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-61303383789948107227) (827835085406667428908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P07AtanRatio = N3.frac (-61303383789948107227) (827835085406667428908) := rfl
  have hInt35 : (827835085406667428908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (827835085406667428908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-61303383789948107227 : Int) * 827835085406667428908 = (-61303383789948107227 : Int) * 827835085406667428908 := rfl
  have hBridge38 : ((q11EdgeS003G004082P07AtanReduced - ((q11EdgeS003G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P07AtanReduced * ((q11EdgeS003G004082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P07AtanDown_exact : rdn q11EdgeS003G004082P07AtanRatio = q11EdgeS003G004082P07AtanDown := by
  have hBridge1 : q11EdgeS003G004082P07AtanRatio = N3.frac (-61303383789948107227) (827835085406667428908) := rfl
  have hInt2 : 0 < (827835085406667428908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-81421752337 : Int) * 827835085406667428908 ≤ (-61303383789948107227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798222881342770820844 rfl
  have hInt4 : (-61303383789948107227 : Int) * 1099511627776 < ((-81421752337 : Int)+1) * 827835085406667428908 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29612204063896608063 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P07AtanRatio) = N3.frac (-81421752337) 1099511627776 := root129_rdn_cert (-81421752337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-81421752337 : Int) * 1099511627776 = (-81421752337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P07AtanRatio) = q11EdgeS003G004082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P07AtanUp_exact : rup q11EdgeS003G004082P07AtanRatio = q11EdgeS003G004082P07AtanUp := by
  have hBridge1 : q11EdgeS003G004082P07AtanRatio = N3.frac (-61303383789948107227) (827835085406667428908) := rfl
  have hInt2 : 0 < (827835085406667428908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-81421752336 : Int)-1) * 827835085406667428908 < (-61303383789948107227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798222881342770820843 rfl
  have hInt4 : (-61303383789948107227 : Int) * 1099511627776 ≤ (-81421752336 : Int) * 827835085406667428908 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29612204063896608064 rfl
  have hBridge5 : (rup q11EdgeS003G004082P07AtanRatio) = N3.frac (-81421752336) 1099511627776 := root129_rup_cert (-81421752336 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P07AtanUp = N3.frac (-5088859521) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-81421752336 : Int) * 68719476736 = (-5088859521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P07AtanRatio) = q11EdgeS003G004082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P07AtanH0 : Rat := ((8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G004082P07AtanH1 : Rat := ((2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G004082P07AtanH2 : Rat := ((1219649311483026780485782368302895041377208060948453645429463156739918767013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G004082P07AtanH3 : Rat := ((144074308624482112007646026802776253342014243924479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082P07AtanH4 : Rat := ((13238518499978271037113815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P07AtanP1 : Rat := ((6629501753627764961569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082P07AtanP2 : Rat := ((43950293501353610835781415107887728046941761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082P07AtanP3 : Rat := ((291368547839678725219516206538366079239675246424562151022146183009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082P07AtanP4 : Rat := ((1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082P07AtanP5 : Rat := ((12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082P07AtanP6 : Rat := ((84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082P07AtanH6_exact : hsum (-q11EdgeS003G004082P07AtanDown ^ 2) 6 0 = q11EdgeS003G004082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge8 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (-6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P07AtanH5_exact : hsum (-q11EdgeS003G004082P07AtanDown ^ 2) 5 1 = q11EdgeS003G004082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge8 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (-6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6629501753627764961569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH6)) = q11EdgeS003G004082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P07AtanDown ^ 2) 5 0 q11EdgeS003G004082P07AtanH6 q11EdgeS003G004082P07AtanH5 q11EdgeS003G004082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f3f2ce6ea9d998cb : q11EdgeS003G004082P07AtanH4 = N3.frac (13238518499978271037113815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanH4_exact : hsum (-q11EdgeS003G004082P07AtanDown ^ 2) 4 2 = q11EdgeS003G004082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge8 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (-6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P07AtanH4 = N3.frac (13238518499978271037113815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3f2ce6ea9d998cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6629501753627764961569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6629501753627764961569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH5) = N3.frac (-6629501753627764961569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6629501753627764961569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13238518499978271037113815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH5)) = N3.frac (13238518499978271037113815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13238518499978271037113815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13238518499978271037113815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH5)) = q11EdgeS003G004082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P07AtanDown ^ 2) 4 1 q11EdgeS003G004082P07AtanH5 q11EdgeS003G004082P07AtanH4 q11EdgeS003G004082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da31370c3592f671 : q11EdgeS003G004082P07AtanH3 = N3.frac (144074308624482112007646026802776253342014243924479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanH3_exact : hsum (-q11EdgeS003G004082P07AtanDown ^ 2) 3 3 = q11EdgeS003G004082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge8 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (-6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P07AtanH3 = N3.frac (144074308624482112007646026802776253342014243924479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da31370c3592f671
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P07AtanH4 = N3.frac (13238518499978271037113815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3f2ce6ea9d998cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6629501753627764961569 : Int) * (13238518499978271037113815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-87764781611039556359824519447966514846153975735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH4) = N3.frac (-87764781611039556359824519447966514846153975735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-87764781611039556359824519447966514846153975735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144074308624482112007646026802776253342014243924479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH4)) = N3.frac (144074308624482112007646026802776253342014243924479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144074308624482112007646026802776253342014243924479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144074308624482112007646026802776253342014243924479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH4)) = q11EdgeS003G004082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P07AtanDown ^ 2) 3 2 q11EdgeS003G004082P07AtanH4 q11EdgeS003G004082P07AtanH3 q11EdgeS003G004082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cb3dc3181d3ed64f : q11EdgeS003G004082P07AtanH2 = N3.frac (1219649311483026780485782368302895041377208060948453645429463156739918767013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanH2_exact : hsum (-q11EdgeS003G004082P07AtanDown ^ 2) 2 4 = q11EdgeS003G004082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge8 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (-6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P07AtanH2 = N3.frac (1219649311483026780485782368302895041377208060948453645429463156739918767013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb3dc3181d3ed64f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P07AtanH3 = N3.frac (144074308624482112007646026802776253342014243924479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da31370c3592f671
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6629501753627764961569 : Int) * (144074308624482112007646026802776253342014243924479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-955140881678711983088559942389498018247655917270058509761988151173347551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH3) = N3.frac (-955140881678711983088559942389498018247655917270058509761988151173347551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-955140881678711983088559942389498018247655917270058509761988151173347551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219649311483026780485782368302895041377208060948453645429463156739918767013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH3)) = N3.frac (1219649311483026780485782368302895041377208060948453645429463156739918767013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219649311483026780485782368302895041377208060948453645429463156739918767013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219649311483026780485782368302895041377208060948453645429463156739918767013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH3)) = q11EdgeS003G004082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P07AtanDown ^ 2) 2 3 q11EdgeS003G004082P07AtanH3 q11EdgeS003G004082P07AtanH2 q11EdgeS003G004082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1289dd8b7bf1a97 : q11EdgeS003G004082P07AtanH1 = N3.frac (2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanH1_exact : hsum (-q11EdgeS003G004082P07AtanDown ^ 2) 1 5 = q11EdgeS003G004082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge8 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (-6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P07AtanH1 = N3.frac (2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1289dd8b7bf1a97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P07AtanH2 = N3.frac (1219649311483026780485782368302895041377208060948453645429463156739918767013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb3dc3181d3ed64f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6629501753627764961569 : Int) * (1219649311483026780485782368302895041377208060948453645429463156739918767013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8085667249287622174127240019487989279373773083705107968227689447869210122081418601891097809923397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH2) = N3.frac (-8085667249287622174127240019487989279373773083705107968227689447869210122081418601891097809923397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8085667249287622174127240019487989279373773083705107968227689447869210122081418601891097809923397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH2)) = N3.frac (2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH2)) = q11EdgeS003G004082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P07AtanDown ^ 2) 1 4 q11EdgeS003G004082P07AtanH2 q11EdgeS003G004082P07AtanH1 q11EdgeS003G004082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_26fa3feaf11833a2 : q11EdgeS003G004082P07AtanH0 = N3.frac (8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanH0_exact : hsum (-q11EdgeS003G004082P07AtanDown ^ 2) 0 6 = q11EdgeS003G004082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge8 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (-6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P07AtanH0 = N3.frac (8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26fa3feaf11833a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P07AtanH1 = N3.frac (2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1289dd8b7bf1a97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6629501753627764961569 : Int) * (2458979359239363522992122830606344703086749950238228841320605367586794573154558416674630112601821883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16301807974211838305232397397779254698681192785677821169334526510404121230169970976773633885661280225757033755980878214427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH1) = N3.frac (-16301807974211838305232397397779254698681192785677821169334526510404121230169970976773633885661280225757033755980878214427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16301807974211838305232397397779254698681192785677821169334526510404121230169970976773633885661280225757033755980878214427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH1)) = N3.frac (8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P07AtanDown ^ 2)) * q11EdgeS003G004082P07AtanH1)) = q11EdgeS003G004082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P07AtanDown ^ 2) 0 5 q11EdgeS003G004082P07AtanH1 q11EdgeS003G004082P07AtanH0 q11EdgeS003G004082P07AtanH1_exact hBridge33
theorem q11EdgeS003G004082P07AtanP0_exact : (q11EdgeS003G004082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e0b33bac24b6d51 : q11EdgeS003G004082P07AtanP1 = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanP1_exact : (q11EdgeS003G004082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P07AtanP1 = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e0b33bac24b6d51
  have hBridge2 : q11EdgeS003G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge10 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6629501753627764961569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P07AtanP0 * (q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6629501753627764961569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6629501753627764961569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P07AtanP0 * (q11EdgeS003G004082P07AtanDown ^ 2)) = q11EdgeS003G004082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07AtanDown ^ 2) 0 q11EdgeS003G004082P07AtanP0 q11EdgeS003G004082P07AtanP1 q11EdgeS003G004082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b05aafd7dad7f5e6 : q11EdgeS003G004082P07AtanP2 = N3.frac (43950293501353610835781415107887728046941761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanP2_exact : (q11EdgeS003G004082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P07AtanP2 = N3.frac (43950293501353610835781415107887728046941761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b05aafd7dad7f5e6
  have hBridge2 : q11EdgeS003G004082P07AtanP1 = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e0b33bac24b6d51
  have hBridge3 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge10 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6629501753627764961569 : Int) * (6629501753627764961569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (43950293501353610835781415107887728046941761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P07AtanP1 * (q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (43950293501353610835781415107887728046941761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43950293501353610835781415107887728046941761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (43950293501353610835781415107887728046941761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P07AtanP1 * (q11EdgeS003G004082P07AtanDown ^ 2)) = q11EdgeS003G004082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07AtanDown ^ 2) 1 q11EdgeS003G004082P07AtanP1 q11EdgeS003G004082P07AtanP2 q11EdgeS003G004082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99b0ec89bf151dc7 : q11EdgeS003G004082P07AtanP3 = N3.frac (291368547839678725219516206538366079239675246424562151022146183009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanP3_exact : (q11EdgeS003G004082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P07AtanP3 = N3.frac (291368547839678725219516206538366079239675246424562151022146183009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99b0ec89bf151dc7
  have hBridge2 : q11EdgeS003G004082P07AtanP2 = N3.frac (43950293501353610835781415107887728046941761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b05aafd7dad7f5e6
  have hBridge3 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge10 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43950293501353610835781415107887728046941761 : Int) * (6629501753627764961569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (291368547839678725219516206538366079239675246424562151022146183009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P07AtanP2 * (q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (291368547839678725219516206538366079239675246424562151022146183009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291368547839678725219516206538366079239675246424562151022146183009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (291368547839678725219516206538366079239675246424562151022146183009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P07AtanP2 * (q11EdgeS003G004082P07AtanDown ^ 2)) = q11EdgeS003G004082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07AtanDown ^ 2) 2 q11EdgeS003G004082P07AtanP2 q11EdgeS003G004082P07AtanP3 q11EdgeS003G004082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3de15dbb6e36a5eb : q11EdgeS003G004082P07AtanP4 = N3.frac (1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanP4_exact : (q11EdgeS003G004082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P07AtanP4 = N3.frac (1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3de15dbb6e36a5eb
  have hBridge2 : q11EdgeS003G004082P07AtanP3 = N3.frac (291368547839678725219516206538366079239675246424562151022146183009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99b0ec89bf151dc7
  have hBridge3 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge10 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291368547839678725219516206538366079239675246424562151022146183009 : Int) * (6629501753627764961569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P07AtanP3 * (q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P07AtanP3 * (q11EdgeS003G004082P07AtanDown ^ 2)) = q11EdgeS003G004082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07AtanDown ^ 2) 3 q11EdgeS003G004082P07AtanP3 q11EdgeS003G004082P07AtanP4 q11EdgeS003G004082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_99f00f7e6a4143b8 : q11EdgeS003G004082P07AtanP5 = N3.frac (12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanP5_exact : (q11EdgeS003G004082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P07AtanP5 = N3.frac (12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99f00f7e6a4143b8
  have hBridge2 : q11EdgeS003G004082P07AtanP4 = N3.frac (1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3de15dbb6e36a5eb
  have hBridge3 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge10 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1931628298855125437036579253968744486561494001580289702270524725474493887421544925781121 : Int) * (6629501753627764961569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P07AtanP4 * (q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P07AtanP4 * (q11EdgeS003G004082P07AtanDown ^ 2)) = q11EdgeS003G004082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07AtanDown ^ 2) 4 q11EdgeS003G004082P07AtanP4 q11EdgeS003G004082P07AtanP5 q11EdgeS003G004082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_674844688bd8c991 : q11EdgeS003G004082P07AtanP6 = N3.frac (84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanP6_exact : (q11EdgeS003G004082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P07AtanP6 = N3.frac (84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_674844688bd8c991
  have hBridge2 : q11EdgeS003G004082P07AtanP5 = N3.frac (12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99f00f7e6a4143b8
  have hBridge3 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81421752337 : Int) * (-81421752337 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6629501753627764961569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P07AtanDown ^ 2) = (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanDown) := pow_two q11EdgeS003G004082P07AtanDown
  have hBridge10 : (q11EdgeS003G004082P07AtanDown ^ 2) = N3.frac (6629501753627764961569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12805733194617070542665273955989166285483420999108972270307566337976743389777876665961108126640705381870738849 : Int) * (6629501753627764961569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P07AtanP5 * (q11EdgeS003G004082P07AtanDown ^ 2)) = N3.frac (84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P07AtanP5 * (q11EdgeS003G004082P07AtanDown ^ 2)) = q11EdgeS003G004082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P07AtanDown ^ 2) 5 q11EdgeS003G004082P07AtanP5 q11EdgeS003G004082P07AtanP6 q11EdgeS003G004082P07AtanP5_exact hBridge19
def q11EdgeS003G004082P07AtanSeries : QI := ⟨((-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233 : Rat) / (45045 * 2 ^ 520)), ((-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082P07AtanShifted : QI := ⟨((2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G004082P07AtanPositive : QI := ⟨((20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G004082P07AtanValue : QI := ⟨((769512672117 : Rat) / 549755813888), ((384756336059 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fd5f362969c5f404 : q11EdgeS003G004082P07AtanSeries.lo = N3.frac (-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd85948c255ab599 : q11EdgeS003G004082P07AtanSeries.hi = N3.frac (-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanSeries_exact : atser q11EdgeS003G004082P07AtanRatio = q11EdgeS003G004082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P07AtanRatio q11EdgeS003G004082P07AtanDown q11EdgeS003G004082P07AtanUp q11EdgeS003G004082P07AtanH0 q11EdgeS003G004082P07AtanP6 q11EdgeS003G004082P07AtanSeries
    q11EdgeS003G004082P07AtanDown_exact q11EdgeS003G004082P07AtanUp_exact q11EdgeS003G004082P07AtanH0_exact q11EdgeS003G004082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P07AtanDown = N3.frac (-81421752337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P07AtanUp = N3.frac (-5088859521) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G004082P07AtanH0 = N3.frac (8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26fa3feaf11833a2
  have hBridge7 : q11EdgeS003G004082P07AtanP6 = N3.frac (84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_674844688bd8c991
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-81421752337 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81421752336 rfl
  have hBridge11 : q11EdgeS003G004082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-81421752337 : Int) * (8931194019596926424852527533592656889853749379367581650788900143902939889058184768414947515230016305699647457129589186333413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-727193467537316467930753338588654757127488670117734690857159448185488832213093776396667556633911923231148376762617235644192498393936181 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanH0) = N3.frac (-727193467537316467930753338588654757127488670117734690857159448185488832213093776396667556633911923231148376762617235644192498393936181) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G004082P07AtanDown) = N3.frac (81421752337) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-81421752337) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (81421752337 : Int) * (84895630670203149933105747870343050418433233536616793370124692447293326837733484016906645288040599223837853617971838139868120294081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6912351014922702199330614320330237038398774960588495170657396283251811683774731122036720793492349698004400143928162417264992856426386789017297 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G004082P07AtanDown) * q11EdgeS003G004082P07AtanP6) = N3.frac (6912351014922702199330614320330237038398774960588495170657396283251811683774731122036720793492349698004400143928162417264992856426386789017297) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6912351014922702199330614320330237038398774960588495170657396283251811683774731122036720793492349698004400143928162417264992856426386789017297 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6912351014922702199330614320330237038398774960588495170657396283251811683774731122036720793492349698004400143928162417264992856426386789017297 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G004082P07AtanDown) * q11EdgeS003G004082P07AtanP6) / (13 : Rat)) = N3.frac (6912351014922702199330614320330237038398774960588495170657396283251811683774731122036720793492349698004400143928162417264992856426386789017297) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-727193467537316467930753338588654757127488670117734690857159448185488832213093776396667556633911923231148376762617235644192498393936181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6912351014922702199330614320330237038398774960588495170657396283251811683774731122036720793492349698004400143928162417264992856426386789017297 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanH0) - (((-q11EdgeS003G004082P07AtanDown) * q11EdgeS003G004082P07AtanP6) / (13 : Rat))) = N3.frac (-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-727193467537316467930753338588654757127488670117734690857159448185488832213093776396667556633911923231148376762617235644192498393936181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6912351014922702199330614320330237038398774960588495170657396283251811683774731122036720793492349698004400143928162417264992856426386789017297 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11428598463892385131877966806563047452988532612970674901759485967432880424082009215221914610149409692575009844047455161503689204707643414419546432243326072266023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanH0) + (((-q11EdgeS003G004082P07AtanDown) * q11EdgeS003G004082P07AtanP6) / (13 : Rat))) = N3.frac (-11428598463892385131877966806563047452988532612970674901759485967432880424082009215221914610149409692575009844047455161503689204707643414419546432243326072266023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5088859521 : Int) * 1099511627776 - (-81421752337 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G004082P07AtanUp - q11EdgeS003G004082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11428598463892385131877966806563047452988532612970674901759485967432880424082009215221914610149409692575009844047455161503689204707643414419546432243326072266023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanH0) + (((-q11EdgeS003G004082P07AtanDown) * q11EdgeS003G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P07AtanUp - q11EdgeS003G004082P07AtanDown)) = N3.frac (-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G004082P07AtanSeries.lo = N3.frac (-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd5f362969c5f404
  have hBridge53 : q11EdgeS003G004082P07AtanSeries.hi = N3.frac (-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd85948c255ab599
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanH0) - (((-q11EdgeS003G004082P07AtanDown) * q11EdgeS003G004082P07AtanP6) / (13 : Rat))) = q11EdgeS003G004082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G004082P07AtanDown * q11EdgeS003G004082P07AtanH0) + (((-q11EdgeS003G004082P07AtanDown) * q11EdgeS003G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P07AtanUp - q11EdgeS003G004082P07AtanDown)) = q11EdgeS003G004082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_731d7584997661a0 : q11EdgeS003G004082P07AtanShifted.lo = N3.frac (2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2adac6772c87c54 : q11EdgeS003G004082P07AtanShifted.hi = N3.frac (2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanShifted_exact : atanS q11EdgeS003G004082P07AtanReduced = q11EdgeS003G004082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P07AtanReduced q11EdgeS003G004082P07AtanRatio q11EdgeS003G004082P07AtanIndex q11EdgeS003G004082P07AtanSeries q11EdgeS003G004082P07AtanShifted
    q11EdgeS003G004082P07AtanIndex_exact q11EdgeS003G004082P07AtanRatio_exact q11EdgeS003G004082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G004082P07AtanSeries.lo = N3.frac (-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd5f362969c5f404
  have hBridge9 : q11EdgeS003G004082P07AtanSeries.hi = N3.frac (-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd85948c255ab599
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11428598463892433034470500220889288814145772501513351005269962845704413079838252150276883169036085407050108746030862331996686626873195060820041467103773962134233 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G004082P07AtanSeries.lo) = N3.frac (2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11428598463751765968428982936500463405772499436728229298423142341942429698835684345246778267791090504162514848206560757391325443379317960355072891431704231288103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G004082P07AtanSeries.hi) = N3.frac (2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G004082P07AtanShifted.lo = N3.frac (2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_731d7584997661a0
  have hBridge21 : q11EdgeS003G004082P07AtanShifted.hi = N3.frac (2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2adac6772c87c54
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G004082P07AtanSeries.lo) = q11EdgeS003G004082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G004082P07AtanSeries.hi) = q11EdgeS003G004082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G004082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bab92aa736a5785d : q11EdgeS003G004082P07AtanPositive.lo = N3.frac (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e2c4307d7ff1a53 : q11EdgeS003G004082P07AtanPositive.hi = N3.frac (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P07AtanPositive_exact : atanP q11EdgeS003G004082P07AtanMagnitude = q11EdgeS003G004082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P07AtanMagnitude q11EdgeS003G004082P07AtanReduced q11EdgeS003G004082P07AtanShifted q11EdgeS003G004082P07AtanPositive
    q11EdgeS003G004082P07AtanReduced_exact q11EdgeS003G004082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P07AtanMagnitude = N3.frac (198390807377448107227) (34271855896875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34271855896875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34271855896874999999 rfl
  have hInt7 : (1 : Int) * 34271855896875000000 < (198390807377448107227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164118951480573107226 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P07AtanShifted.lo = N3.frac (2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_731d7584997661a0
  have hBridge24 : q11EdgeS003G004082P07AtanShifted.hi = N3.frac (2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2adac6772c87c54
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2522291363672501542243941043376505929595655845357120620154576753026114658451301629046485529345031872785861398675471618650139837155327343677076393281292056311808980828143473033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P07AtanShifted.hi) = N3.frac (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2522291363659086485409649385452863892873030800889219098059972049422662112029416957687507477783567341864358846944562576765306167889531983520516378974125292332214998407758753399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P07AtanShifted.lo) = N3.frac (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P07AtanPositive.lo = N3.frac (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bab92aa736a5785d
  have hBridge46 : q11EdgeS003G004082P07AtanPositive.hi = N3.frac (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e2c4307d7ff1a53
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P07AtanShifted.hi) = q11EdgeS003G004082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P07AtanShifted.lo) = q11EdgeS003G004082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P07AtanValue_exact : atanI q11EdgeS003G004082P07AtanArgument = q11EdgeS003G004082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P07AtanArgument q11EdgeS003G004082P07AtanMagnitude q11EdgeS003G004082P07AtanPositive q11EdgeS003G004082P07AtanValue
    q11EdgeS003G004082P07AtanMagnitude_exact q11EdgeS003G004082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P07AtanArgument = N3.frac (198390807377448107227) (34271855896875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34271855896875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34271855896874999999 rfl
  have hInt7 : (0 : Int) * 34271855896875000000 ≤ (198390807377448107227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198390807377448107227 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P07AtanPositive.lo = N3.frac (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bab92aa736a5785d
  have hBridge10 : q11EdgeS003G004082P07AtanPositive.hi = N3.frac (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e2c4307d7ff1a53
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1539025344234 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11519571656870502766255147782891358835639845523851383813383132574589262178117272498968400862322757911182499068040001679623411928609621548529641166900485750472957197164899991552 rfl
  have hInt13 : (20639081614787995387729027584488892527333776968574805937733205573646502495733400023562120418354855478700815427322381475760089378304404751730027378697322887831675938904002539127 : Int) * 1099511627776 < ((1539025344234 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3225416336397668287219265206468561545520018572549601530844353392999772507787584033503289268559277364703670000612592660237607203501319204479077185625858441527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P07AtanPositive.lo) = N3.frac (1539025344234) 1099511627776 := root129_rdn_cert (1539025344234 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1539025344236 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11524594721243334762421471330245152136572788901671447873017702632108260835185268999238304086838753650905682438504713129002651529876122868815596632060480243613317128443444330495 rfl
  have hInt17 : (20639081614801410444637044182378875419323774077989507061733609597731959968876422124759043643345844292284676429707700694024353892913463083585892488665044355576313513087018979721 : Int) * 1099511627776 ≤ (1539025344236 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3220393272024836291052941659114768244587075194729537471209783335480773850719587533233386044043281624980486630147881210858367602234817884193121720465863948386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G004082P07AtanPositive.hi) = N3.frac (1539025344236) 1099511627776 := root129_rup_cert (1539025344236 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P07AtanValue.lo = N3.frac (769512672117) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G004082P07AtanValue.hi = N3.frac (384756336059) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1539025344234 : Int) * 549755813888 = (769512672117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P07AtanPositive.lo) = q11EdgeS003G004082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1539025344236 : Int) * 274877906944 = (384756336059 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P07AtanPositive.hi) = q11EdgeS003G004082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P07 : EV := ⟨⟨((-355416120119 : Rat) / 549755813888), ((-710832240235 : Rat) / 1099511627776)⟩, ⟨((268667996391 : Rat) / 1099511627776), ((537335992785 : Rat) / 2199023255552)⟩, ⟨((769512672117 : Rat) / 549755813888), ((384756336059 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G004082P07AtU_exact : edge q11EdgeS003G004082P07U q11EdgeS003G004082Y = q11EdgeS003G004082P07 := by
  refine q11Edge082_exact q11EdgeS003G004082P07U q11EdgeS003G004082Y q11EdgeS003G004082P07LogArgument q11EdgeS003G004082P07AtanArgument q11EdgeS003G004082P07LogValue q11EdgeS003G004082P07AtanValue q11EdgeS003G004082P07
    q11EdgeS003G004082P07LogArgument_exact q11EdgeS003G004082P07AtanArgument_exact q11EdgeS003G004082P07LogValue_exact q11EdgeS003G004082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P07U = N3.frac (198390807377448107227) (157683455632490505625) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (157683455632490505625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157683455632490505624 rfl
  have hInt18 : (0 : Int) * 157683455632490505625 ≤ (198390807377448107227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198390807377448107227 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P07LogValue.lo = N3.frac (268667996391) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G004082P07LogValue.hi = N3.frac (537335992785) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (268667996391 : Int) * (1099511627776 : Int) = (268667996391 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.lo) = N3.frac (268667996391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (537335992785 : Int) * (2199023255552 : Int) = (537335992785 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.hi) = N3.frac (537335992785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P07AtanValue.lo = N3.frac (769512672117) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G004082P07AtanValue.hi = N3.frac (384756336059) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((268667996391 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830843631385 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.lo) - (1 : Rat)) = N3.frac (-830843631385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (157683455632490505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34674958595164862294521806848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (198390807377448107227 : Int) * (-830843631385 : Int) * (34674958595164862294521806848000 : Int) = (-32966347766976206752575108503879 : Int) * 157683455632490505625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.lo) - (1 : Rat))) = N3.frac (-32966347766976206752575108503879) (34674958595164862294521806848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (769512672117 : Int) * (2167184912197803893407612928 : Int) = (659315685240326120998359375 : Int) * 252293529011984809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P07AtanValue.lo) = N3.frac (659315685240326120998359375) (2167184912197803893407612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34674958595164862294521806848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34674958595164862294521806848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32966347766976206752575108503879 : Int) * 2167184912197803893407612928 + (659315685240326120998359375 : Int) * 34674958595164862294521806848000) * (34674958595164862294521806848000 : Int) = (-22417296803130988816601358503879 : Int) * 34674958595164862294521806848000 * 2167184912197803893407612928 := rfl
  have hBridge57 : ((q11EdgeS003G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P07AtanValue.lo)) = N3.frac (-22417296803130988816601358503879) (34674958595164862294521806848000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((537335992785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1661687262767 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1661687262767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (157683455632490505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (198390807377448107227 : Int) * (-1661687262767 : Int) * (346749585951648622945218068480000 : Int) = (-329663477669166895103618740717109 : Int) * 157683455632490505625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.hi) - (1 : Rat))) = N3.frac (-329663477669166895103618740717109) (346749585951648622945218068480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (384756336059 : Int) * (1083592456098901946703806464 : Int) = (329657842620591458697890625 : Int) * 252293529011984809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P07AtanValue.hi) = N3.frac (329657842620591458697890625) (1083592456098901946703806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346749585951648622945218068480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-329663477669166895103618740717109 : Int) * 1083592456098901946703806464 + (329657842620591458697890625 : Int) * 346749585951648622945218068480000) * (346749585951648622945218068480000 : Int) = (-224172968030577628320293740717109 : Int) * 346749585951648622945218068480000 * 1083592456098901946703806464 := rfl
  have hBridge77 : ((q11EdgeS003G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P07AtanValue.hi)) = N3.frac (-224172968030577628320293740717109) (346749585951648622945218068480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34674958595164862294521806848000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-710832240238 : Int) * 34674958595164862294521806848000 ≤ (-22417296803130988816601358503879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12657852665901296014430249680896 rfl
  have hInt80 : (-22417296803130988816601358503879 : Int) * 1099511627776 < ((-710832240238 : Int)+1) * 34674958595164862294521806848000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22017105929263566280091557167103 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P07AtanValue.lo))) = N3.frac (-710832240238) 1099511627776 := root129_rdn_cert (-710832240238 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346749585951648622945218068480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-710832240235 : Int)-1) * 346749585951648622945218068480000 < (-224172968030577628320293740717109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238207569678144370850653238460415 rfl
  have hInt84 : (-224172968030577628320293740717109 : Int) * 1099511627776 ≤ (-710832240235 : Int) * 346749585951648622945218068480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108542016273504252094564830019584 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P07AtanValue.hi))) = N3.frac (-710832240235) 1099511627776 := root129_rup_cert (-710832240235 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P07.g.lo = N3.frac (-355416120119) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-710832240238 : Int) * 549755813888 = (-355416120119 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P07AtanValue.lo))) = q11EdgeS003G004082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P07.g.hi = N3.frac (-710832240235) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-710832240235 : Int) * 1099511627776 = (-710832240235 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P07AtanValue.hi))) = q11EdgeS003G004082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P07.l.lo = N3.frac (268667996391) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (268667996391 : Int) * 1099511627776 = (268667996391 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.lo) = q11EdgeS003G004082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P07.l.hi = N3.frac (537335992785) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (537335992785 : Int) * 2199023255552 = (537335992785 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P07LogValue.hi) = q11EdgeS003G004082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P07.a.lo = N3.frac (769512672117) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (769512672117 : Int) * 549755813888 = (769512672117 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G004082P07AtanValue.lo = q11EdgeS003G004082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P07.a.hi = N3.frac (384756336059) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (384756336059 : Int) * 274877906944 = (384756336059 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G004082P07AtanValue.hi = q11EdgeS003G004082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P07_exact : edge (q11EdgeS003G004082X - pinnedEdge 7) q11EdgeS003G004082Y = q11EdgeS003G004082P07 := by
  rw [q11EdgeS003G004082P07U_exact]
  exact q11EdgeS003G004082P07AtU_exact

end Li2Lean.P0.Q11Data
end
