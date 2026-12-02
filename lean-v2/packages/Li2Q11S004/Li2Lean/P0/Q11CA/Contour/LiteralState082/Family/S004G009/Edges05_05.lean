/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G009.Coordinates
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
def q11EdgeS004G009082P05U : Rat := ((55886275202589990397 : Rat) / 42899836419635202500)
def q11EdgeS004G009082P05LogArgument : Rat := ((3909345127824662584310047184056552217609 : Rat) / 1840395964831458910247283177216006250000)
def q11EdgeS004G009082P05AtanArgument : Rat := ((55886275202589990397 : Rat) / 28036928715625000000)
theorem q11EdgeS004G009082P05U_exact : q11EdgeS004G009082X - pinnedEdge 5 = q11EdgeS004G009082P05U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (28 : Int) * 85799672839270405000) * (42899836419635202500 : Int) = (55886275202589990397 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 5) = N3.frac (55886275202589990397) (42899836419635202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P05U = N3.frac (55886275202589990397) (42899836419635202500) := rfl
  have hInt9 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55886275202589990397 : Int) * 42899836419635202500 = (55886275202589990397 : Int) * 42899836419635202500 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 5) = q11EdgeS004G009082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P05LogArgument_exact : q11EdgeS004G009082P05U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P05LogArgument := by
  have hBridge1 : q11EdgeS004G009082P05U = N3.frac (55886275202589990397) (42899836419635202500) := rfl
  have hInt2 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55886275202589990397 : Int) * (55886275202589990397 : Int) * (1840395964831458910247283177216006250000 : Int) = (3123275756019624872190906559056552217609 : Int) * 42899836419635202500 * 42899836419635202500 := rfl
  have hBridge6 : (q11EdgeS004G009082P05U * q11EdgeS004G009082P05U) = N3.frac (3123275756019624872190906559056552217609) (1840395964831458910247283177216006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05U ^ 2) = (q11EdgeS004G009082P05U * q11EdgeS004G009082P05U) := pow_two q11EdgeS004G009082P05U
  have hBridge8 : (q11EdgeS004G009082P05U ^ 2) = N3.frac (3123275756019624872190906559056552217609) (1840395964831458910247283177216006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt10 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11214771486250000 : Int) * (11214771486250000 : Int) * (294463354373033425639565308354561 : Int) = (125771099488806033939062500000000 : Int) * 17159934567854081 * 17159934567854081 := rfl
  have hBridge14 : (q11EdgeS004G009082Y * q11EdgeS004G009082Y) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G009082Y ^ 2) = (q11EdgeS004G009082Y * q11EdgeS004G009082Y) := pow_two q11EdgeS004G009082Y
  have hBridge16 : (q11EdgeS004G009082Y ^ 2) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := hBridge15.trans hBridge14
  have hInt17 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3123275756019624872190906559056552217609 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 1840395964831458910247283177216006250000) * (1840395964831458910247283177216006250000 : Int) = (3909345127824662584310047184056552217609 : Int) * 1840395964831458910247283177216006250000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P05U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (3909345127824662584310047184056552217609) (1840395964831458910247283177216006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P05LogArgument = N3.frac (3909345127824662584310047184056552217609) (1840395964831458910247283177216006250000) := rfl
  have hInt23 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3909345127824662584310047184056552217609 : Int) * 1840395964831458910247283177216006250000 = (3909345127824662584310047184056552217609 : Int) * 1840395964831458910247283177216006250000 := rfl
  have hBridge26 : ((q11EdgeS004G009082P05U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P05AtanArgument_exact : q11EdgeS004G009082P05U / q11EdgeS004G009082Y = q11EdgeS004G009082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P05U = N3.frac (55886275202589990397) (42899836419635202500) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55886275202589990397 : Int) * 17159934567854081 * (28036928715625000000 : Int) = (55886275202589990397 : Int) * 42899836419635202500 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P05U / q11EdgeS004G009082Y) = N3.frac (55886275202589990397) (28036928715625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P05AtanArgument = N3.frac (55886275202589990397) (28036928715625000000) := rfl
  have hInt10 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55886275202589990397 : Int) * 28036928715625000000 = (55886275202589990397 : Int) * 28036928715625000000 := rfl
  have hBridge13 : (q11EdgeS004G009082P05U / q11EdgeS004G009082Y) = q11EdgeS004G009082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P05LogK : Int := 1
def q11EdgeS004G009082P05LogDown : Rat := ((1167784136449 : Rat) / 1099511627776)
def q11EdgeS004G009082P05LogUp : Rat := ((583892068225 : Rat) / 549755813888)
def q11EdgeS004G009082P05LogY : Rat := ((68272508673 : Rat) / 2267295764225)
theorem q11EdgeS004G009082P05LogK_exact : logRed q11EdgeS004G009082P05LogArgument = q11EdgeS004G009082P05LogK := by
  have hBridge1 : q11EdgeS004G009082P05LogArgument = N3.frac (3909345127824662584310047184056552217609) (1840395964831458910247283177216006250000) := rfl
  have hInt2 : (1840395964831458910247283177216006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (559438229037312330304166780105970829289 : Int) * 3909345127824662584310047184056552217609 + (-1188351396546427808949501128379423679635 : Int) * 1840395964831458910247283177216006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P05LogArgument.num = (3909345127824662584310047184056552217609 : Int) ∧ q11EdgeS004G009082P05LogArgument.den = (1840395964831458910247283177216006250000 : Nat) := N3.canonical hInt2 (559438229037312330304166780105970829289) (-1188351396546427808949501128379423679635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3909345127824662584310047184056552217609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3909345127824662584310047184056552217609 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3909345127824662584310047184056552217609 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1840395964831458910247283177216006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1840395964831458910247283177216006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1840395964831458910247283177216006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3680791929662917820494566354432012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3909345127824662584310047184056552217609 : Int) * 1 * (3680791929662917820494566354432012500000 : Int) = (3909345127824662584310047184056552217609 : Int) * 1840395964831458910247283177216006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P05LogArgument / pow2z (1 : Int)) = N3.frac (3909345127824662584310047184056552217609) (3680791929662917820494566354432012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3680791929662917820494566354432012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3680791929662917820494566354432012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3909345127824662584310047184056552217609 : Int) * 3 ≤ (4 : Int) * 3680791929662917820494566354432012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2995132335177683529048123865558393347173 rfl
  have hBridge42 : (q11EdgeS004G009082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3680791929662917820494566354432012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3680791929662917820494566354432012499999 rfl
  have hInt45 : (2 : Int) * 3680791929662917820494566354432012500000 ≤ (3909345127824662584310047184056552217609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4366451524148152111941008843305631652827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3909345127824662584310047184056552217609 : Int) - (Nat.log2 1840395964831458910247283177216006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G009082P05LogDown_exact : rdn (q11EdgeS004G009082P05LogArgument / pow2z q11EdgeS004G009082P05LogK) = q11EdgeS004G009082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogArgument = N3.frac (3909345127824662584310047184056552217609) (1840395964831458910247283177216006250000) := rfl
  have hInt10 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680791929662917820494566354432012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3909345127824662584310047184056552217609 : Int) * 1 * (3680791929662917820494566354432012500000 : Int) = (3909345127824662584310047184056552217609 : Int) * 1840395964831458910247283177216006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P05LogArgument / pow2z q11EdgeS004G009082P05LogK) = N3.frac (3909345127824662584310047184056552217609) (3680791929662917820494566354432012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3680791929662917820494566354432012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1167784136449 : Int) * 3680791929662917820494566354432012500000 ≤ (3909345127824662584310047184056552217609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2810713328802452906267022427940548207584 rfl
  have hInt18 : (3909345127824662584310047184056552217609 : Int) * 1099511627776 < ((1167784136449 : Int)+1) * 3680791929662917820494566354432012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870078600860464914227543926491464292415 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P05LogArgument / pow2z q11EdgeS004G009082P05LogK)) = N3.frac (1167784136449) 1099511627776 := root129_rdn_cert (1167784136449 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P05LogDown = N3.frac (1167784136449) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1167784136449 : Int) * 1099511627776 = (1167784136449 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P05LogArgument / pow2z q11EdgeS004G009082P05LogK)) = q11EdgeS004G009082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P05LogUp_exact : rup (q11EdgeS004G009082P05LogArgument / pow2z q11EdgeS004G009082P05LogK) = q11EdgeS004G009082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G009082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogArgument = N3.frac (3909345127824662584310047184056552217609) (1840395964831458910247283177216006250000) := rfl
  have hInt10 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680791929662917820494566354432012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3909345127824662584310047184056552217609 : Int) * 1 * (3680791929662917820494566354432012500000 : Int) = (3909345127824662584310047184056552217609 : Int) * 1840395964831458910247283177216006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P05LogArgument / pow2z q11EdgeS004G009082P05LogK) = N3.frac (3909345127824662584310047184056552217609) (3680791929662917820494566354432012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3680791929662917820494566354432012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1167784136450 : Int)-1) * 3680791929662917820494566354432012500000 < (3909345127824662584310047184056552217609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2810713328802452906267022427940548207583 rfl
  have hInt18 : (3909345127824662584310047184056552217609 : Int) * 1099511627776 ≤ (1167784136450 : Int) * 3680791929662917820494566354432012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870078600860464914227543926491464292416 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P05LogArgument / pow2z q11EdgeS004G009082P05LogK)) = N3.frac (1167784136450) 1099511627776 := root129_rup_cert (1167784136450 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P05LogUp = N3.frac (583892068225) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1167784136450 : Int) * 549755813888 = (583892068225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P05LogArgument / pow2z q11EdgeS004G009082P05LogK)) = q11EdgeS004G009082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P05LogY_exact : logCoordinate q11EdgeS004G009082P05LogDown = q11EdgeS004G009082P05LogY := by
  have hBridge1 : q11EdgeS004G009082P05LogDown = N3.frac (1167784136449) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1167784136449 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (68272508673 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P05LogDown - (1 : Rat)) = N3.frac (68272508673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1167784136449 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2267295764225 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P05LogDown + (1 : Rat)) = N3.frac (2267295764225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68272508673 : Int) * 1099511627776 * (2267295764225 : Int) = (68272508673 : Int) * 1099511627776 * (2267295764225 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P05LogDown - (1 : Rat)) / (q11EdgeS004G009082P05LogDown + (1 : Rat))) = N3.frac (68272508673) (2267295764225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P05LogDown = ((q11EdgeS004G009082P05LogDown - (1 : Rat)) / (q11EdgeS004G009082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P05LogDown = N3.frac (68272508673) (2267295764225) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt23 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68272508673 : Int) * 2267295764225 = (68272508673 : Int) * 2267295764225 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P05LogDown = q11EdgeS004G009082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P05LogH0 : Rat := ((276505519743721405297388299883165756630232548032500841493385429720623870407448129709687311486748991896117230941074985494912668 : Rat) / 276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125)
def q11EdgeS004G009082P05LogH1 : Rat := ((53801266427741021909233806130567672719383598250294751986072639326178738986390143583712190120993176301 : Rat) / 161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375)
def q11EdgeS004G009082P05LogH2 : Rat := ((2093394908466769616310727872651265769757682812902971415138733466639477121248 : Rat) / 10460195107110368579004548213111210286008182685995929022173296988827392578125)
def q11EdgeS004G009082P05LogH3 : Rat := ((290892007323657753814235419304759307708693821631287 : Rat) / 2034807978651334479758843093222499527181255592578125)
def q11EdgeS004G009082P05LogH4 : Rat := ((56588881126163438430345236 : Rat) / 508922378164790052195211875)
def q11EdgeS004G009082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P05LogP1 : Rat := ((4661135440504860220929 : Rat) / 5140630082472626789850625)
def q11EdgeS004G009082P05LogP2 : Rat := ((21726183594730437336291667090196478689623041 : Rat) / 26426077644822525711153806405487006846509812890625)
def q11EdgeS004G009082P05LogP3 : Rat := ((101268684340313324564467911644597484700145029446933968898988825089 : Rat) / 135846689702732059467591535235210523194911463454492584703549311543212890625)
def q11EdgeS004G009082P05LogP4 : Rat := ((472027053591933988180903695370121773046926507749940438659854887006317367279134678087681 : Rat) / 698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625)
def q11EdgeS004G009082P05LogP5 : Rat := ((2200182028374450493011440062002033627928098121114786550713657079630746895449360738030714905705931924893275649 : Rat) / 3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625)
def q11EdgeS004G009082P05LogP6 : Rat := ((10255346428018021168430236021074204895434220079568610901519585243635751243888913884757366182456182733029975539550353938900635857921 : Rat) / 18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625)
theorem q11EdgeS004G009082P05LogH6_exact : hsum (q11EdgeS004G009082P05LogY ^ 2) 6 0 = q11EdgeS004G009082P05LogH6 := by
  have hBridge1 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt2 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge6 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge8 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P05LogH5_exact : hsum (q11EdgeS004G009082P05LogY ^ 2) 5 1 = q11EdgeS004G009082P05LogH5 := by
  have hBridge1 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt2 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge6 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge8 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4661135440504860220929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5140630082472626789850625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH6)) = q11EdgeS004G009082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 5 0 q11EdgeS004G009082P05LogH6 q11EdgeS004G009082P05LogH5 q11EdgeS004G009082P05LogH6_exact hBridge32
theorem q11EdgeS004G009082P05LogH4_exact : hsum (q11EdgeS004G009082P05LogY ^ 2) 4 2 = q11EdgeS004G009082P05LogH4 := by
  have hBridge1 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt2 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge6 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge8 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogH4 = N3.frac (56588881126163438430345236) (508922378164790052195211875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56546930907198894688356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4661135440504860220929 : Int) * (1 : Int) * (56546930907198894688356875 : Int) = (4661135440504860220929 : Int) * 5140630082472626789850625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH5) = N3.frac (4661135440504860220929) (56546930907198894688356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56546930907198894688356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (508922378164790052195211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56546930907198894688356875 + (4661135440504860220929 : Int) * 9) * (508922378164790052195211875 : Int) = (56588881126163438430345236 : Int) * 9 * 56546930907198894688356875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH5)) = N3.frac (56588881126163438430345236) (508922378164790052195211875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (508922378164790052195211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (508922378164790052195211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56588881126163438430345236 : Int) * 508922378164790052195211875 = (56588881126163438430345236 : Int) * 508922378164790052195211875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH5)) = q11EdgeS004G009082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 4 1 q11EdgeS004G009082P05LogH5 q11EdgeS004G009082P05LogH4 q11EdgeS004G009082P05LogH5_exact hBridge32
theorem q11EdgeS004G009082P05LogH3_exact : hsum (q11EdgeS004G009082P05LogY ^ 2) 3 3 = q11EdgeS004G009082P05LogH3 := by
  have hBridge1 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt2 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge6 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge8 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogH3 = N3.frac (290892007323657753814235419304759307708693821631287) (2034807978651334479758843093222499527181255592578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P05LogH4 = N3.frac (56588881126163438430345236) (508922378164790052195211875) := rfl
  have hInt19 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (508922378164790052195211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (290686854093047782822691870460357075311607941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4661135440504860220929 : Int) * (56588881126163438430345236 : Int) * (290686854093047782822691870460357075311607941796875 : Int) = (29307604372852998791935549200318913869411404916 : Int) * 5140630082472626789850625 * 508922378164790052195211875 := rfl
  have hBridge23 : ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH4) = N3.frac (29307604372852998791935549200318913869411404916) (290686854093047782822691870460357075311607941796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (290686854093047782822691870460357075311607941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2034807978651334479758843093222499527181255592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 290686854093047782822691870460357075311607941796875 + (29307604372852998791935549200318913869411404916 : Int) * 7) * (2034807978651334479758843093222499527181255592578125 : Int) = (290892007323657753814235419304759307708693821631287 : Int) * 7 * 290686854093047782822691870460357075311607941796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH4)) = N3.frac (290892007323657753814235419304759307708693821631287) (2034807978651334479758843093222499527181255592578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2034807978651334479758843093222499527181255592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2034807978651334479758843093222499527181255592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (290892007323657753814235419304759307708693821631287 : Int) * 2034807978651334479758843093222499527181255592578125 = (290892007323657753814235419304759307708693821631287 : Int) * 2034807978651334479758843093222499527181255592578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH4)) = q11EdgeS004G009082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 3 2 q11EdgeS004G009082P05LogH4 q11EdgeS004G009082P05LogH3 q11EdgeS004G009082P05LogH4_exact hBridge32
theorem q11EdgeS004G009082P05LogH2_exact : hsum (q11EdgeS004G009082P05LogY ^ 2) 2 4 = q11EdgeS004G009082P05LogH2 := by
  have hBridge1 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt2 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge6 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge8 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogH2 = N3.frac (2093394908466769616310727872651265769757682812902971415138733466639477121248) (10460195107110368579004548213111210286008182685995929022173296988827392578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P05LogH3 = N3.frac (290892007323657753814235419304759307708693821631287) (2034807978651334479758843093222499527181255592578125) := rfl
  have hInt19 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2034807978651334479758843093222499527181255592578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10460195107110368579004548213111210286008182685995929022173296988827392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4661135440504860220929 : Int) * (290892007323657753814235419304759307708693821631287 : Int) * (10460195107110368579004548213111210286008182685995929022173296988827392578125 : Int) = (1355887044695900509818230029023712556046275703785610704074068873998605623 : Int) * 5140630082472626789850625 * 2034807978651334479758843093222499527181255592578125 := rfl
  have hBridge23 : ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH3) = N3.frac (1355887044695900509818230029023712556046275703785610704074068873998605623) (10460195107110368579004548213111210286008182685995929022173296988827392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10460195107110368579004548213111210286008182685995929022173296988827392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10460195107110368579004548213111210286008182685995929022173296988827392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10460195107110368579004548213111210286008182685995929022173296988827392578125 + (1355887044695900509818230029023712556046275703785610704074068873998605623 : Int) * 5) * (10460195107110368579004548213111210286008182685995929022173296988827392578125 : Int) = (2093394908466769616310727872651265769757682812902971415138733466639477121248 : Int) * 5 * 10460195107110368579004548213111210286008182685995929022173296988827392578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH3)) = N3.frac (2093394908466769616310727872651265769757682812902971415138733466639477121248) (10460195107110368579004548213111210286008182685995929022173296988827392578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10460195107110368579004548213111210286008182685995929022173296988827392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10460195107110368579004548213111210286008182685995929022173296988827392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2093394908466769616310727872651265769757682812902971415138733466639477121248 : Int) * 10460195107110368579004548213111210286008182685995929022173296988827392578125 = (2093394908466769616310727872651265769757682812902971415138733466639477121248 : Int) * 10460195107110368579004548213111210286008182685995929022173296988827392578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH3)) = q11EdgeS004G009082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 2 3 q11EdgeS004G009082P05LogH3 q11EdgeS004G009082P05LogH2 q11EdgeS004G009082P05LogH3_exact hBridge32
theorem q11EdgeS004G009082P05LogH1_exact : hsum (q11EdgeS004G009082P05LogY ^ 2) 1 5 = q11EdgeS004G009082P05LogH1 := by
  have hBridge1 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt2 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge6 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge8 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogH1 = N3.frac (53801266427741021909233806130567672719383598250294751986072639326178738986390143583712190120993176301) (161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P05LogH2 = N3.frac (2093394908466769616310727872651265769757682812902971415138733466639477121248) (10460195107110368579004548213111210286008182685995929022173296988827392578125) := rfl
  have hInt19 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10460195107110368579004548213111210286008182685995929022173296988827392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53771993636144541246023162192226004118555670454939775121064257115983074474591930336812951202392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4661135440504860220929 : Int) * (2093394908466769616310727872651265769757682812902971415138733466639477121248 : Int) * (53771993636144541246023162192226004118555670454939775121064257115983074474591930336812951202392578125 : Int) = (9757597198826887736881312780556200275975931784992288336127403398554837266071082299746306200199392 : Int) * 5140630082472626789850625 * 10460195107110368579004548213111210286008182685995929022173296988827392578125 := rfl
  have hBridge23 : ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH2) = N3.frac (9757597198826887736881312780556200275975931784992288336127403398554837266071082299746306200199392) (53771993636144541246023162192226004118555670454939775121064257115983074474591930336812951202392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53771993636144541246023162192226004118555670454939775121064257115983074474591930336812951202392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53771993636144541246023162192226004118555670454939775121064257115983074474591930336812951202392578125 + (9757597198826887736881312780556200275975931784992288336127403398554837266071082299746306200199392 : Int) * 3) * (161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375 : Int) = (53801266427741021909233806130567672719383598250294751986072639326178738986390143583712190120993176301 : Int) * 3 * 53771993636144541246023162192226004118555670454939775121064257115983074474591930336812951202392578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH2)) = N3.frac (53801266427741021909233806130567672719383598250294751986072639326178738986390143583712190120993176301) (161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53801266427741021909233806130567672719383598250294751986072639326178738986390143583712190120993176301 : Int) * 161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375 = (53801266427741021909233806130567672719383598250294751986072639326178738986390143583712190120993176301 : Int) * 161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH2)) = q11EdgeS004G009082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 1 4 q11EdgeS004G009082P05LogH2 q11EdgeS004G009082P05LogH1 q11EdgeS004G009082P05LogH2_exact hBridge32
theorem q11EdgeS004G009082P05LogH0_exact : hsum (q11EdgeS004G009082P05LogY ^ 2) 0 6 = q11EdgeS004G009082P05LogH0 := by
  have hBridge1 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt2 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge6 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge8 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P05LogH0 = N3.frac (276505519743721405297388299883165756630232548032500841493385429720623870407448129709687311486748991896117230941074985494912668) (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P05LogH1 = N3.frac (53801266427741021909233806130567672719383598250294751986072639326178738986390143583712190120993176301) (161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375) := rfl
  have hInt19 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4661135440504860220929 : Int) * (53801266427741021909233806130567672719383598250294751986072639326178738986390143583712190120993176301 : Int) * (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 : Int) = (83591663230129331872638493312256751792944671542821409520545450634882444761743169260913683182280050055064757889408102334543 : Int) * 5140630082472626789850625 * 161315980908433623738069486576678012355667011364819325363192771347949223423775791010438853607177734375 := rfl
  have hBridge23 : ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH1) = N3.frac (83591663230129331872638493312256751792944671542821409520545450634882444761743169260913683182280050055064757889408102334543) (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 + (83591663230129331872638493312256751792944671542821409520545450634882444761743169260913683182280050055064757889408102334543 : Int) * 1) * (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 : Int) = (276505519743721405297388299883165756630232548032500841493385429720623870407448129709687311486748991896117230941074985494912668 : Int) * 1 * 276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH1)) = N3.frac (276505519743721405297388299883165756630232548032500841493385429720623870407448129709687311486748991896117230941074985494912668) (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276505519743721405297388299883165756630232548032500841493385429720623870407448129709687311486748991896117230941074985494912668 : Int) * 276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 = (276505519743721405297388299883165756630232548032500841493385429720623870407448129709687311486748991896117230941074985494912668 : Int) * 276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P05LogY ^ 2) * q11EdgeS004G009082P05LogH1)) = q11EdgeS004G009082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 0 5 q11EdgeS004G009082P05LogH1 q11EdgeS004G009082P05LogH0 q11EdgeS004G009082P05LogH1_exact hBridge32
theorem q11EdgeS004G009082P05LogP0_exact : (q11EdgeS004G009082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P05LogP0 := by
  have hBridge1 : q11EdgeS004G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P05LogP1_exact : (q11EdgeS004G009082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P05LogP1 := by
  have hBridge1 : q11EdgeS004G009082P05LogP1 = N3.frac (4661135440504860220929) (5140630082472626789850625) := rfl
  have hBridge2 : q11EdgeS004G009082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt4 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge8 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge10 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4661135440504860220929 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 1 * 5140630082472626789850625 := rfl
  have hBridge15 : (q11EdgeS004G009082P05LogP0 * (q11EdgeS004G009082P05LogY ^ 2)) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4661135440504860220929 : Int) * 5140630082472626789850625 = (4661135440504860220929 : Int) * 5140630082472626789850625 := rfl
  have hBridge19 : (q11EdgeS004G009082P05LogP0 * (q11EdgeS004G009082P05LogY ^ 2)) = q11EdgeS004G009082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 0 q11EdgeS004G009082P05LogP0 q11EdgeS004G009082P05LogP1 q11EdgeS004G009082P05LogP0_exact hBridge19
theorem q11EdgeS004G009082P05LogP2_exact : (q11EdgeS004G009082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P05LogP2 := by
  have hBridge1 : q11EdgeS004G009082P05LogP2 = N3.frac (21726183594730437336291667090196478689623041) (26426077644822525711153806405487006846509812890625) := rfl
  have hBridge2 : q11EdgeS004G009082P05LogP1 = N3.frac (4661135440504860220929) (5140630082472626789850625) := rfl
  have hBridge3 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt4 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge8 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge10 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge9.trans hBridge8
  have hInt11 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26426077644822525711153806405487006846509812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4661135440504860220929 : Int) * (4661135440504860220929 : Int) * (26426077644822525711153806405487006846509812890625 : Int) = (21726183594730437336291667090196478689623041 : Int) * 5140630082472626789850625 * 5140630082472626789850625 := rfl
  have hBridge15 : (q11EdgeS004G009082P05LogP1 * (q11EdgeS004G009082P05LogY ^ 2)) = N3.frac (21726183594730437336291667090196478689623041) (26426077644822525711153806405487006846509812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26426077644822525711153806405487006846509812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26426077644822525711153806405487006846509812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21726183594730437336291667090196478689623041 : Int) * 26426077644822525711153806405487006846509812890625 = (21726183594730437336291667090196478689623041 : Int) * 26426077644822525711153806405487006846509812890625 := rfl
  have hBridge19 : (q11EdgeS004G009082P05LogP1 * (q11EdgeS004G009082P05LogY ^ 2)) = q11EdgeS004G009082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 1 q11EdgeS004G009082P05LogP1 q11EdgeS004G009082P05LogP2 q11EdgeS004G009082P05LogP1_exact hBridge19
theorem q11EdgeS004G009082P05LogP3_exact : (q11EdgeS004G009082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P05LogP3 := by
  have hBridge1 : q11EdgeS004G009082P05LogP3 = N3.frac (101268684340313324564467911644597484700145029446933968898988825089) (135846689702732059467591535235210523194911463454492584703549311543212890625) := rfl
  have hBridge2 : q11EdgeS004G009082P05LogP2 = N3.frac (21726183594730437336291667090196478689623041) (26426077644822525711153806405487006846509812890625) := rfl
  have hBridge3 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt4 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge8 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge10 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge9.trans hBridge8
  have hInt11 : (26426077644822525711153806405487006846509812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135846689702732059467591535235210523194911463454492584703549311543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21726183594730437336291667090196478689623041 : Int) * (4661135440504860220929 : Int) * (135846689702732059467591535235210523194911463454492584703549311543212890625 : Int) = (101268684340313324564467911644597484700145029446933968898988825089 : Int) * 26426077644822525711153806405487006846509812890625 * 5140630082472626789850625 := rfl
  have hBridge15 : (q11EdgeS004G009082P05LogP2 * (q11EdgeS004G009082P05LogY ^ 2)) = N3.frac (101268684340313324564467911644597484700145029446933968898988825089) (135846689702732059467591535235210523194911463454492584703549311543212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135846689702732059467591535235210523194911463454492584703549311543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135846689702732059467591535235210523194911463454492584703549311543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101268684340313324564467911644597484700145029446933968898988825089 : Int) * 135846689702732059467591535235210523194911463454492584703549311543212890625 = (101268684340313324564467911644597484700145029446933968898988825089 : Int) * 135846689702732059467591535235210523194911463454492584703549311543212890625 := rfl
  have hBridge19 : (q11EdgeS004G009082P05LogP2 * (q11EdgeS004G009082P05LogY ^ 2)) = q11EdgeS004G009082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 2 q11EdgeS004G009082P05LogP2 q11EdgeS004G009082P05LogP3 q11EdgeS004G009082P05LogP2_exact hBridge19
theorem q11EdgeS004G009082P05LogP4_exact : (q11EdgeS004G009082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P05LogP4 := by
  have hBridge1 : q11EdgeS004G009082P05LogP4 = N3.frac (472027053591933988180903695370121773046926507749940438659854887006317367279134678087681) (698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625) := rfl
  have hBridge2 : q11EdgeS004G009082P05LogP3 = N3.frac (101268684340313324564467911644597484700145029446933968898988825089) (135846689702732059467591535235210523194911463454492584703549311543212890625) := rfl
  have hBridge3 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt4 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge8 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge10 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge9.trans hBridge8
  have hInt11 : (135846689702732059467591535235210523194911463454492584703549311543212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101268684340313324564467911644597484700145029446933968898988825089 : Int) * (4661135440504860220929 : Int) * (698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625 : Int) = (472027053591933988180903695370121773046926507749940438659854887006317367279134678087681 : Int) * 135846689702732059467591535235210523194911463454492584703549311543212890625 * 5140630082472626789850625 := rfl
  have hBridge15 : (q11EdgeS004G009082P05LogP3 * (q11EdgeS004G009082P05LogY ^ 2)) = N3.frac (472027053591933988180903695370121773046926507749940438659854887006317367279134678087681) (698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472027053591933988180903695370121773046926507749940438659854887006317367279134678087681 : Int) * 698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625 = (472027053591933988180903695370121773046926507749940438659854887006317367279134678087681 : Int) * 698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625 := rfl
  have hBridge19 : (q11EdgeS004G009082P05LogP3 * (q11EdgeS004G009082P05LogY ^ 2)) = q11EdgeS004G009082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 3 q11EdgeS004G009082P05LogP3 q11EdgeS004G009082P05LogP4 q11EdgeS004G009082P05LogP3_exact hBridge19
theorem q11EdgeS004G009082P05LogP5_exact : (q11EdgeS004G009082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P05LogP5 := by
  have hBridge1 : q11EdgeS004G009082P05LogP5 = N3.frac (2200182028374450493011440062002033627928098121114786550713657079630746895449360738030714905705931924893275649) (3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625) := rfl
  have hBridge2 : q11EdgeS004G009082P05LogP4 = N3.frac (472027053591933988180903695370121773046926507749940438659854887006317367279134678087681) (698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625) := rfl
  have hBridge3 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt4 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge8 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge10 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge9.trans hBridge8
  have hInt11 : (698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (472027053591933988180903695370121773046926507749940438659854887006317367279134678087681 : Int) * (4661135440504860220929 : Int) * (3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625 : Int) = (2200182028374450493011440062002033627928098121114786550713657079630746895449360738030714905705931924893275649 : Int) * 698337579690188847350950158340597456085138577336880196377457884623156811358336757620947418212890625 * 5140630082472626789850625 := rfl
  have hBridge15 : (q11EdgeS004G009082P05LogP4 * (q11EdgeS004G009082P05LogY ^ 2)) = N3.frac (2200182028374450493011440062002033627928098121114786550713657079630746895449360738030714905705931924893275649) (3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2200182028374450493011440062002033627928098121114786550713657079630746895449360738030714905705931924893275649 : Int) * 3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625 = (2200182028374450493011440062002033627928098121114786550713657079630746895449360738030714905705931924893275649 : Int) * 3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625 := rfl
  have hBridge19 : (q11EdgeS004G009082P05LogP4 * (q11EdgeS004G009082P05LogY ^ 2)) = q11EdgeS004G009082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 4 q11EdgeS004G009082P05LogP4 q11EdgeS004G009082P05LogP5 q11EdgeS004G009082P05LogP4_exact hBridge19
theorem q11EdgeS004G009082P05LogP6_exact : (q11EdgeS004G009082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P05LogP6 := by
  have hBridge1 : q11EdgeS004G009082P05LogP6 = N3.frac (10255346428018021168430236021074204895434220079568610901519585243635751243888913884757366182456182733029975539550353938900635857921) (18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625) := rfl
  have hBridge2 : q11EdgeS004G009082P05LogP5 = N3.frac (2200182028374450493011440062002033627928098121114786550713657079630746895449360738030714905705931924893275649) (3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625) := rfl
  have hBridge3 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hInt4 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge8 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge10 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge9.trans hBridge8
  have hInt11 : (3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2200182028374450493011440062002033627928098121114786550713657079630746895449360738030714905705931924893275649 : Int) * (4661135440504860220929 : Int) * (18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625 : Int) = (10255346428018021168430236021074204895434220079568610901519585243635751243888913884757366182456182733029975539550353938900635857921 : Int) * 3589895169876510077474229368699396102317397446246208053037206289220636207307615409615927244202165088909898262119293212890625 * 5140630082472626789850625 := rfl
  have hBridge15 : (q11EdgeS004G009082P05LogP5 * (q11EdgeS004G009082P05LogY ^ 2)) = N3.frac (10255346428018021168430236021074204895434220079568610901519585243635751243888913884757366182456182733029975539550353938900635857921) (18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10255346428018021168430236021074204895434220079568610901519585243635751243888913884757366182456182733029975539550353938900635857921 : Int) * 18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625 = (10255346428018021168430236021074204895434220079568610901519585243635751243888913884757366182456182733029975539550353938900635857921 : Int) * 18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625 := rfl
  have hBridge19 : (q11EdgeS004G009082P05LogP5 * (q11EdgeS004G009082P05LogY ^ 2)) = q11EdgeS004G009082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05LogY ^ 2) 5 q11EdgeS004G009082P05LogP5 q11EdgeS004G009082P05LogP6 q11EdgeS004G009082P05LogP5_exact hBridge19
def q11EdgeS004G009082P05LogPositive : QI := ⟨((414180052541 : Rat) / 549755813888), ((207090026271 : Rat) / 274877906944)⟩
theorem q11EdgeS004G009082P05LogPositive_exact : logPos q11EdgeS004G009082P05LogArgument q11EdgeS004G009082P05LogK = q11EdgeS004G009082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P05LogArgument q11EdgeS004G009082P05LogK q11EdgeS004G009082P05LogDown q11EdgeS004G009082P05LogUp q11EdgeS004G009082P05LogY q11EdgeS004G009082P05LogH0 q11EdgeS004G009082P05LogP6 q11EdgeS004G009082P05LogPositive
    q11EdgeS004G009082P05LogDown_exact q11EdgeS004G009082P05LogUp_exact q11EdgeS004G009082P05LogY_exact q11EdgeS004G009082P05LogH0_exact q11EdgeS004G009082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P05LogDown = N3.frac (1167784136449) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P05LogUp = N3.frac (583892068225) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G009082P05LogY = N3.frac (68272508673) (2267295764225) := rfl
  have hBridge7 : q11EdgeS004G009082P05LogH0 = N3.frac (276505519743721405297388299883165756630232548032500841493385429720623870407448129709687311486748991896117230941074985494912668) (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125) := rfl
  have hBridge8 : q11EdgeS004G009082P05LogP6 = N3.frac (10255346428018021168430236021074204895434220079568610901519585243635751243888913884757366182456182733029975539550353938900635857921) (18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1167784136449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1167784136448 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2267295764225 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2267295764224 rfl
  have hInt15 : (0 : Int) * 2267295764225 ≤ (68272508673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68272508673 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G009082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68272508673 : Int) * (276505519743721405297388299883165756630232548032500841493385429720623870407448129709687311486748991896117230941074985494912668 : Int) * (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 : Int) = (18877725494835592380461690848022159006234158889555802786736955022733125159363330479402255945597123073801670364449285899144774323407569564 : Int) * 2267295764225 * 276421928080491275965515661389853499878439603360958020083864884269988987962686386540426397803566711846062166183185577392578125 := rfl
  have hBridge21 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0) = N3.frac (18877725494835592380461690848022159006234158889555802786736955022733125159363330479402255945597123073801670364449285899144774323407569564) (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (18877725494835592380461690848022159006234158889555802786736955022733125159363330479402255945597123073801670364449285899144774323407569564 : Int) * (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 : Int) = (37755450989671184760923381696044318012468317779111605573473910045466250318726660958804511891194246147603340728898571798289548646815139128 : Int) * 1 * 626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) = N3.frac (37755450989671184760923381696044318012468317779111605573473910045466250318726660958804511891194246147603340728898571798289548646815139128) (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (41841408603503080218723744222956847405020214830678698720297709438608349510662048238469727819145763573298374897968247352952119134450797767643941938877105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68272508673 : Int) * (10255346428018021168430236021074204895434220079568610901519585243635751243888913884757366182456182733029975539550353938900635857921 : Int) * (41841408603503080218723744222956847405020214830678698720297709438608349510662048238469727819145763573298374897968247352952119134450797767643941938877105712890625 : Int) = (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833 : Int) * 2267295764225 * 18454323103190368559479173135822977460235772266950545919263595733853292053583644205323627938003745720069863858728811167460081146154463291168212890625 := rfl
  have hBridge31 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) = N3.frac (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833) (41841408603503080218723744222956847405020214830678698720297709438608349510662048238469727819145763573298374897968247352952119134450797767643941938877105712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2267295764225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (68272508673 : Int) * (68272508673 : Int) * (5140630082472626789850625 : Int) = (4661135440504860220929 : Int) * 2267295764225 * 2267295764225 := rfl
  have hBridge36 : (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) = N3.frac (4661135440504860220929) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G009082P05LogY ^ 2) = (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogY) := pow_two q11EdgeS004G009082P05LogY
  have hBridge38 : (q11EdgeS004G009082P05LogY ^ 2) = N3.frac (4661135440504860220929) (5140630082472626789850625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5140630082472626789850625 - (4661135440504860220929 : Int) * 1) * (5140630082472626789850625 : Int) = (5135968947032121929629696 : Int) * 1 * 5140630082472626789850625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2)) = N3.frac (5135968947032121929629696) (5140630082472626789850625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (41841408603503080218723744222956847405020214830678698720297709438608349510662048238469727819145763573298374897968247352952119134450797767643941938877105712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5140630082472626789850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (41803469971585682050190489126970622288941423740996967389531478201062399181244430011136654260586888918782174984924518381250167981141194178560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5135968947032121929629696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833 : Int) * 5140630082472626789850625 * (41803469971585682050190489126970622288941423740996967389531478201062399181244430011136654260586888918782174984924518381250167981141194178560000000000000000000000 : Int) = (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833 : Int) * 41841408603503080218723744222956847405020214830678698720297709438608349510662048238469727819145763573298374897968247352952119134450797767643941938877105712890625 * (5135968947032121929629696 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))) = N3.frac (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833) (41803469971585682050190489126970622288941423740996967389531478201062399181244430011136654260586888918782174984924518381250167981141194178560000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (41803469971585682050190489126970622288941423740996967389531478201062399181244430011136654260586888918782174984924518381250167981141194178560000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833 : Int) * (20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000 : Int) = (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833 : Int) * 1 * 41803469971585682050190489126970622288941423740996967389531478201062399181244430011136654260586888918782174984924518381250167981141194178560000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2)))) = N3.frac (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833) (20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G009082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G009082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G009082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((583892068225 : Int) * 1099511627776 - (1167784136449 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G009082P05LogUp - q11EdgeS004G009082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1167784136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1167784136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1167784136449 : Int) = (1 : Int) * 1099511627776 * (1167784136449 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G009082P05LogUp - q11EdgeS004G009082P05LogDown) / q11EdgeS004G009082P05LogDown) = N3.frac (1) (1167784136449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((37755450989671184760923381696044318012468317779111605573473910045466250318726660958804511891194246147603340728898571798289548646815139128 : Int) * 20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000 - (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833 : Int) * 626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125) * (229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 : Int) = (13850773133153171464628956737800867964524589139111193602377586767949603496154435456894061795999715539392814234089764168932890449750562330981155447632157032144629 : Int) * 626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 * 20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) = N3.frac (13850773133153171464628956737800867964524589139111193602377586767949603496154435456894061795999715539392814234089764168932890449750562330981155447632157032144629) (229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G009082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13850773133153171464628956737800867964524589139111193602377586767949603496154435456894061795999715539392814234089764168932890449750562330981155447632157032144629 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000) * (229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 : Int) = (173218538549501410596383785879757716236818267057002117059934778919032158780734822060155673561799475576021561921983027078620226062932838975996525054964777943391989 : Int) * 229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) + ((q11EdgeS004G009082P05LogK : Rat) * L2.lo)) = N3.frac (173218538549501410596383785879757716236818267057002117059934778919032158780734822060155673561799475576021561921983027078620226062932838975996525054964777943391989) (229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((37755450989671184760923381696044318012468317779111605573473910045466250318726660958804511891194246147603340728898571798289548646815139128 : Int) * 20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000 + (700158227951479920421950882544225664500111848483338737872558232425484644851276411445647405192376636083261848592929393813813373695126268248833 : Int) * 626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125) * (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Int) = (2770154626630634296006487550546685242761501711016831644276009486916611145870143314050944796545559318239411429664410032552930223759001798977009933784986986723791 : Int) * 626730266675805454853679206237114216667677665102789192674189331372565863695193356555179823465401649365787879633164695039303302764892578125 * 20901734985792841025095244563485311144470711870498483694765739100531199590622215005568327130293444459391087492462259190625083990570597089280000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) = N3.frac (2770154626630634296006487550546685242761501711016831644276009486916611145870143314050944796545559318239411429664410032552930223759001798977009933784986986723791) (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1167784136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2770154626630634296006487550546685242761501711016831644276009486916611145870143314050944796545559318239411429664410032552930223759001798977009933784986986723791 : Int) * 1167784136449 + (1 : Int) * 45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000) * (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Int) = (2770154626670011279760156203354803465844489886113580753990457871807752791936352625885303275961161999820144920447942182814655507850256599361009933784986986723791 : Int) * 45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 * 1167784136449 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) + ((q11EdgeS004G009082P05LogUp - q11EdgeS004G009082P05LogDown) / q11EdgeS004G009082P05LogDown)) = N3.frac (2770154626670011279760156203354803465844489886113580753990457871807752791936352625885303275961161999820144920447942182814655507850256599361009933784986986723791) (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G009082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2770154626670011279760156203354803465844489886113580753990457871807752791936352625885303275961161999820144920447942182814655507850256599361009933784986986723791 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000) * (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Int) = (34643707709939659106157105848714917370558435007731433130019731868139360512980914572558794268220482880158144777713240342562783022970128898583459040030766482569679 : Int) * 45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) + ((q11EdgeS004G009082P05LogUp - q11EdgeS004G009082P05LogDown) / q11EdgeS004G009082P05LogDown)) + ((q11EdgeS004G009082P05LogK : Rat) * L2.hi)) = N3.frac (34643707709939659106157105848714917370558435007731433130019731868139360512980914572558794268220482880158144777713240342562783022970128898583459040030766482569679) (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (828360105082 : Int) * 229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 ≤ (173218538549501410596383785879757716236818267057002117059934778919032158780734822060155673561799475576021561921983027078620226062932838975996525054964777943391989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39892663094680109526853630270887663443718686951064320076111403516368231229534985306708385648371696020315254339147405936892876892730761973330866885307408228286464 rfl
  have hInt114 : (173218538549501410596383785879757716236818267057002117059934778919032158780734822060155673561799475576021561921983027078620226062932838975996525054964777943391989 : Int) * 1099511627776 < ((828360105082 : Int)+1) * 229919084843721251276047690198338422589177830575483320642423130105843195496844365061251598433227889053301962417084851096875923896276567982080000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190026421749041141749194059927450759145459143624419000566311726589474964267309379754543212784856193032986708077937445159983047003545806008749133114692591771713535 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) + ((q11EdgeS004G009082P05LogK : Rat) * L2.lo))) = N3.frac (828360105082) 1099511627776 := root129_rdn_cert (828360105082 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((828360105084 : Int)-1) * 45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 < (34643707709939659106157105848714917370558435007731433130019731868139360512980914572558794268220482880158144777713240342562783022970128898583459040030766482569679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5290170591918136986659826282480918661624415655008612891759603226041632288361585384927411411526701658453790171607790716110694292760657510322400371129688631803903 rfl
  have hInt118 : (34643707709939659106157105848714917370558435007731433130019731868139360512980914572558794268220482880158144777713240342562783022970128898583459040030766482569679 : Int) * 1099511627776 ≤ (828360105084 : Int) * 45983816968744250255209538039667684517835566115096664128484626021168639099368873012250319686645577810660392483416970219375184779255313596416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40693646376826113268549711757186765856211150460088051236725022795127006811007287627322908275118876152206602311809179503264490486494656086093599628870311368196096 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) + ((q11EdgeS004G009082P05LogUp - q11EdgeS004G009082P05LogDown) / q11EdgeS004G009082P05LogDown)) + ((q11EdgeS004G009082P05LogK : Rat) * L2.hi))) = N3.frac (828360105084) 1099511627776 := root129_rup_cert (828360105084 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G009082P05LogPositive.lo = N3.frac (414180052541) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G009082P05LogPositive.hi = N3.frac (207090026271) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (828360105082 : Int) * 549755813888 = (414180052541 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) + ((q11EdgeS004G009082P05LogK : Rat) * L2.lo))) = q11EdgeS004G009082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (828360105084 : Int) * 274877906944 = (207090026271 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P05LogY * q11EdgeS004G009082P05LogP6) / ((1 : Rat) - (q11EdgeS004G009082P05LogY ^ 2))))) + ((q11EdgeS004G009082P05LogUp - q11EdgeS004G009082P05LogDown) / q11EdgeS004G009082P05LogDown)) + ((q11EdgeS004G009082P05LogK : Rat) * L2.hi))) = q11EdgeS004G009082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G009082P05LogValue : QI := ⟨((414180052541 : Rat) / 549755813888), ((207090026271 : Rat) / 274877906944)⟩
theorem q11EdgeS004G009082P05LogValue_exact : logI q11EdgeS004G009082P05LogArgument = q11EdgeS004G009082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P05LogArgument q11EdgeS004G009082P05LogK q11EdgeS004G009082P05LogPositive q11EdgeS004G009082P05LogValue q11EdgeS004G009082P05LogK_exact q11EdgeS004G009082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P05LogArgument = N3.frac (3909345127824662584310047184056552217609) (1840395964831458910247283177216006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1840395964831458910247283177216006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1840395964831458910247283177216006249999 rfl
  have hInt7 : (0 : Int) * 1840395964831458910247283177216006250000 < (3909345127824662584310047184056552217609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3909345127824662584310047184056552217608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P05LogPositive.lo = N3.frac (414180052541) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G009082P05LogPositive.hi = N3.frac (207090026271) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G009082P05LogValue.lo = N3.frac (414180052541) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G009082P05LogValue.hi = N3.frac (207090026271) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (414180052541 : Int) * 549755813888 = (414180052541 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G009082P05LogPositive.lo = q11EdgeS004G009082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (207090026271 : Int) * 274877906944 = (207090026271 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G009082P05LogPositive.hi = q11EdgeS004G009082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P05AtanMagnitude : Rat := ((55886275202589990397 : Rat) / 28036928715625000000)
def q11EdgeS004G009082P05AtanReduced : Rat := ((28036928715625000000 : Rat) / 55886275202589990397)
def q11EdgeS004G009082P05AtanRatio : Rat := ((187582228660009603 : Rat) / 139809479120804980794)
def q11EdgeS004G009082P05AtanDown : Rat := ((1475213575 : Rat) / 1099511627776)
def q11EdgeS004G009082P05AtanUp : Rat := ((184401697 : Rat) / 137438953472)
def q11EdgeS004G009082P05AtanIndex : Nat := 2
theorem q11EdgeS004G009082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P05AtanArgument = q11EdgeS004G009082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P05AtanArgument = N3.frac (55886275202589990397) (28036928715625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28036928715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036928715624999999 rfl
  have hInt5 : (0 : Int) * 28036928715625000000 ≤ (55886275202589990397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55886275202589990397 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P05AtanMagnitude = N3.frac (55886275202589990397) (28036928715625000000) := rfl
  have hInt8 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55886275202589990397 : Int) * 28036928715625000000 = (55886275202589990397 : Int) * 28036928715625000000 := rfl
  have hBridge11 : q11EdgeS004G009082P05AtanArgument = q11EdgeS004G009082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P05AtanMagnitude = q11EdgeS004G009082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P05AtanMagnitude = N3.frac (55886275202589990397) (28036928715625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28036928715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036928715624999999 rfl
  have hInt5 : (1 : Int) * 28036928715625000000 < (55886275202589990397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27849346486964990396 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (28036928715625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 28036928715625000000 * (55886275202589990397 : Int) = (28036928715625000000 : Int) * 1 * (55886275202589990397 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P05AtanMagnitude) = N3.frac (28036928715625000000) (55886275202589990397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P05AtanReduced = N3.frac (28036928715625000000) (55886275202589990397) := rfl
  have hInt14 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28036928715625000000 : Int) * 55886275202589990397 = (28036928715625000000 : Int) * 55886275202589990397 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P05AtanMagnitude) = q11EdgeS004G009082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P05AtanIndex_exact : atIdx q11EdgeS004G009082P05AtanReduced = q11EdgeS004G009082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P05AtanReduced = N3.frac (28036928715625000000) (55886275202589990397) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (55886275202589990397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55886275202589990396 rfl
  have hInt12 : (1 : Int) * 55886275202589990397 ≤ (28036928715625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168409154522410009603 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (55886275202589990397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55886275202589990396 rfl
  have hInt24 : (3 : Int) * 55886275202589990397 ≤ (28036928715625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56636604117230028809 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (55886275202589990397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55886275202589990396 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (28036928715625000000 : Int) * 8 < (5 : Int) * 55886275202589990397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55135946287949951984 rfl
  have hBridge37 : q11EdgeS004G009082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G009082P05AtanIndex]
theorem q11EdgeS004G009082P05AtanRatio_exact : (q11EdgeS004G009082P05AtanReduced - (q11EdgeS004G009082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P05AtanReduced * ((q11EdgeS004G009082P05AtanIndex : Rat) / 4)) = q11EdgeS004G009082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P05AtanReduced = N3.frac (28036928715625000000) (55886275202589990397) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G009082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G009082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111772550405179980794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((28036928715625000000 : Int) * 2 - (1 : Int) * 55886275202589990397) * (111772550405179980794 : Int) = (187582228660009603 : Int) * 55886275202589990397 * 2 := rfl
  have hBridge16 : (q11EdgeS004G009082P05AtanReduced - ((q11EdgeS004G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (187582228660009603) (111772550405179980794) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28036928715625000000 : Int) * (1 : Int) * (55886275202589990397 : Int) = (14018464357812500000 : Int) * 55886275202589990397 * 2 := rfl
  have hBridge22 : (q11EdgeS004G009082P05AtanReduced * ((q11EdgeS004G009082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (14018464357812500000) (55886275202589990397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 55886275202589990397 + (14018464357812500000 : Int) * 1) * (55886275202589990397 : Int) = (69904739560402490397 : Int) * 1 * 55886275202589990397 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P05AtanReduced * ((q11EdgeS004G009082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (69904739560402490397) (55886275202589990397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (111772550405179980794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (55886275202589990397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139809479120804980794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69904739560402490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (187582228660009603 : Int) * 55886275202589990397 * (139809479120804980794 : Int) = (187582228660009603 : Int) * 111772550405179980794 * (69904739560402490397 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P05AtanReduced - ((q11EdgeS004G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P05AtanReduced * ((q11EdgeS004G009082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (187582228660009603) (139809479120804980794) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P05AtanRatio = N3.frac (187582228660009603) (139809479120804980794) := rfl
  have hInt35 : (139809479120804980794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139809479120804980794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (187582228660009603 : Int) * 139809479120804980794 = (187582228660009603 : Int) * 139809479120804980794 := rfl
  have hBridge38 : ((q11EdgeS004G009082P05AtanReduced - ((q11EdgeS004G009082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P05AtanReduced * ((q11EdgeS004G009082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P05AtanDown_exact : rdn q11EdgeS004G009082P05AtanRatio = q11EdgeS004G009082P05AtanDown := by
  have hBridge1 : q11EdgeS004G009082P05AtanRatio = N3.frac (187582228660009603) (139809479120804980794) := rfl
  have hInt2 : 0 < (139809479120804980794 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1475213575 : Int) * 139809479120804980794 ≤ (187582228660009603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63126425275398454378 rfl
  have hInt4 : (187582228660009603 : Int) * 1099511627776 < ((1475213575 : Int)+1) * 139809479120804980794 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76683053845406526415 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P05AtanRatio) = N3.frac (1475213575) 1099511627776 := root129_rdn_cert (1475213575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1475213575 : Int) * 1099511627776 = (1475213575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P05AtanRatio) = q11EdgeS004G009082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P05AtanUp_exact : rup q11EdgeS004G009082P05AtanRatio = q11EdgeS004G009082P05AtanUp := by
  have hBridge1 : q11EdgeS004G009082P05AtanRatio = N3.frac (187582228660009603) (139809479120804980794) := rfl
  have hInt2 : 0 < (139809479120804980794 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1475213576 : Int)-1) * 139809479120804980794 < (187582228660009603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63126425275398454377 rfl
  have hInt4 : (187582228660009603 : Int) * 1099511627776 ≤ (1475213576 : Int) * 139809479120804980794 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76683053845406526416 rfl
  have hBridge5 : (rup q11EdgeS004G009082P05AtanRatio) = N3.frac (1475213576) 1099511627776 := root129_rup_cert (1475213576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P05AtanUp = N3.frac (184401697) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1475213576 : Int) * 137438953472 = (184401697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P05AtanRatio) = q11EdgeS004G009082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P05AtanH0 : Rat := ((162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G009082P05AtanH1 : Rat := ((44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G009082P05AtanH2 : Rat := ((111311221954221507239604905745503688654606852271590164216005472845260855263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G009082P05AtanH3 : Rat := ((13153496319488456763553908645941293074700161734909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G009082P05AtanH4 : Rat := ((1208924039042281285749301 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G009082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P05AtanP1 : Rat := ((2176255091864280625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082P05AtanP2 : Rat := ((4736086224865208502164804748750390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082P05AtanP3 : Rat := ((10306931762371188354093033800495324787147877453369140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082P05AtanP4 : Rat := ((22430512729357982312729397648631277450967284294352866880272461090087890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082P05AtanP5 : Rat := ((48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082P05AtanP6 : Rat := ((106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082P05AtanH6_exact : hsum (-q11EdgeS004G009082P05AtanDown ^ 2) 6 0 = q11EdgeS004G009082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge8 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (-2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P05AtanH5_exact : hsum (-q11EdgeS004G009082P05AtanDown ^ 2) 5 1 = q11EdgeS004G009082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge8 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (-2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2176255091864280625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH6)) = q11EdgeS004G009082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P05AtanDown ^ 2) 5 0 q11EdgeS004G009082P05AtanH6 q11EdgeS004G009082P05AtanH5 q11EdgeS004G009082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea0abb68b80577ee : q11EdgeS004G009082P05AtanH4 = N3.frac (1208924039042281285749301) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanH4_exact : hsum (-q11EdgeS004G009082P05AtanDown ^ 2) 4 2 = q11EdgeS004G009082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge8 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (-2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P05AtanH4 = N3.frac (1208924039042281285749301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea0abb68b80577ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2176255091864280625 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-197841371987661875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH5) = N3.frac (-197841371987661875) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-197841371987661875 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208924039042281285749301 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH5)) = N3.frac (1208924039042281285749301) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208924039042281285749301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208924039042281285749301 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH5)) = q11EdgeS004G009082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P05AtanDown ^ 2) 4 1 q11EdgeS004G009082P05AtanH5 q11EdgeS004G009082P05AtanH4 q11EdgeS004G009082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_243bd8ae85551c4c : q11EdgeS004G009082P05AtanH3 = N3.frac (13153496319488456763553908645941293074700161734909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanH3_exact : hsum (-q11EdgeS004G009082P05AtanDown ^ 2) 3 3 = q11EdgeS004G009082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge8 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (-2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P05AtanH3 = N3.frac (13153496319488456763553908645941293074700161734909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_243bd8ae85551c4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P05AtanH4 = N3.frac (1208924039042281285749301) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea0abb68b80577ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2176255091864280625 : Int) * (1208924039042281285749301 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2630927095642897036406929322014600461593125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH4) = N3.frac (-2630927095642897036406929322014600461593125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2630927095642897036406929322014600461593125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13153496319488456763553908645941293074700161734909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH4)) = N3.frac (13153496319488456763553908645941293074700161734909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13153496319488456763553908645941293074700161734909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13153496319488456763553908645941293074700161734909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH4)) = q11EdgeS004G009082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P05AtanDown ^ 2) 3 2 q11EdgeS004G009082P05AtanH4 q11EdgeS004G009082P05AtanH3 q11EdgeS004G009082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_51401ee62e9d786d : q11EdgeS004G009082P05AtanH2 = N3.frac (111311221954221507239604905745503688654606852271590164216005472845260855263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanH2_exact : hsum (-q11EdgeS004G009082P05AtanDown ^ 2) 2 4 = q11EdgeS004G009082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge8 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (-2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P05AtanH2 = N3.frac (111311221954221507239604905745503688654606852271590164216005472845260855263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51401ee62e9d786d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P05AtanH3 = N3.frac (13153496319488456763553908645941293074700161734909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_243bd8ae85551c4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2176255091864280625 : Int) * (13153496319488456763553908645941293074700161734909 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-28625363341104828567360260035568504926646314766029131143567234838125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH3) = N3.frac (-28625363341104828567360260035568504926646314766029131143567234838125) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-28625363341104828567360260035568504926646314766029131143567234838125 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111311221954221507239604905745503688654606852271590164216005472845260855263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH3)) = N3.frac (111311221954221507239604905745503688654606852271590164216005472845260855263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111311221954221507239604905745503688654606852271590164216005472845260855263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111311221954221507239604905745503688654606852271590164216005472845260855263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH3)) = q11EdgeS004G009082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P05AtanDown ^ 2) 2 3 q11EdgeS004G009082P05AtanH3 q11EdgeS004G009082P05AtanH2 q11EdgeS004G009082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_acdf07b485457fda : q11EdgeS004G009082P05AtanH1 = N3.frac (44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanH1_exact : hsum (-q11EdgeS004G009082P05AtanDown ^ 2) 1 5 = q11EdgeS004G009082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge8 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (-2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P05AtanH1 = N3.frac (44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acdf07b485457fda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P05AtanH2 = N3.frac (111311221954221507239604905745503688654606852271590164216005472845260855263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51401ee62e9d786d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2176255091864280625 : Int) * (111311221954221507239604905745503688654606852271590164216005472845260855263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-48448322711901931310398363724543061096931424365948405790236110167164607312648094841548035875 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH2) = N3.frac (-48448322711901931310398363724543061096931424365948405790236110167164607312648094841548035875) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-48448322711901931310398363724543061096931424365948405790236110167164607312648094841548035875 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH2)) = N3.frac (44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH2)) = q11EdgeS004G009082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P05AtanDown ^ 2) 1 4 q11EdgeS004G009082P05AtanH2 q11EdgeS004G009082P05AtanH1 q11EdgeS004G009082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_363167231b8c2ebb : q11EdgeS004G009082P05AtanH0 = N3.frac (162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanH0_exact : hsum (-q11EdgeS004G009082P05AtanDown ^ 2) 0 6 = q11EdgeS004G009082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge8 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (-2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P05AtanH0 = N3.frac (162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_363167231b8c2ebb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P05AtanH1 = N3.frac (44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_acdf07b485457fda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2176255091864280625 : Int) * (44855679306016399828364145431196869863595698038065342220482083528156447076786138902387362277632221 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-97617400488749431601372418000415034604780338604790567445631766517594852748345161881857796332650639838300510486018125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH1) = N3.frac (-97617400488749431601372418000415034604780338604790567445631766517594852748345161881857796332650639838300510486018125) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-97617400488749431601372418000415034604780338604790567445631766517594852748345161881857796332650639838300510486018125 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH1)) = N3.frac (162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P05AtanDown ^ 2)) * q11EdgeS004G009082P05AtanH1)) = q11EdgeS004G009082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P05AtanDown ^ 2) 0 5 q11EdgeS004G009082P05AtanH1 q11EdgeS004G009082P05AtanH0 q11EdgeS004G009082P05AtanH1_exact hBridge33
theorem q11EdgeS004G009082P05AtanP0_exact : (q11EdgeS004G009082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6bcde5b7e3ecc8b : q11EdgeS004G009082P05AtanP1 = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanP1_exact : (q11EdgeS004G009082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P05AtanP1 = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6bcde5b7e3ecc8b
  have hBridge2 : q11EdgeS004G009082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge10 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2176255091864280625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P05AtanP0 * (q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2176255091864280625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2176255091864280625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P05AtanP0 * (q11EdgeS004G009082P05AtanDown ^ 2)) = q11EdgeS004G009082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05AtanDown ^ 2) 0 q11EdgeS004G009082P05AtanP0 q11EdgeS004G009082P05AtanP1 q11EdgeS004G009082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6374145fcbf354e7 : q11EdgeS004G009082P05AtanP2 = N3.frac (4736086224865208502164804748750390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanP2_exact : (q11EdgeS004G009082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P05AtanP2 = N3.frac (4736086224865208502164804748750390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6374145fcbf354e7
  have hBridge2 : q11EdgeS004G009082P05AtanP1 = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6bcde5b7e3ecc8b
  have hBridge3 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge10 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2176255091864280625 : Int) * (2176255091864280625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4736086224865208502164804748750390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P05AtanP1 * (q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (4736086224865208502164804748750390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4736086224865208502164804748750390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4736086224865208502164804748750390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P05AtanP1 * (q11EdgeS004G009082P05AtanDown ^ 2)) = q11EdgeS004G009082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05AtanDown ^ 2) 1 q11EdgeS004G009082P05AtanP1 q11EdgeS004G009082P05AtanP2 q11EdgeS004G009082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_936933e9745a6a0f : q11EdgeS004G009082P05AtanP3 = N3.frac (10306931762371188354093033800495324787147877453369140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanP3_exact : (q11EdgeS004G009082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P05AtanP3 = N3.frac (10306931762371188354093033800495324787147877453369140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_936933e9745a6a0f
  have hBridge2 : q11EdgeS004G009082P05AtanP2 = N3.frac (4736086224865208502164804748750390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6374145fcbf354e7
  have hBridge3 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge10 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4736086224865208502164804748750390625 : Int) * (2176255091864280625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10306931762371188354093033800495324787147877453369140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P05AtanP2 * (q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (10306931762371188354093033800495324787147877453369140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10306931762371188354093033800495324787147877453369140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10306931762371188354093033800495324787147877453369140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P05AtanP2 * (q11EdgeS004G009082P05AtanDown ^ 2)) = q11EdgeS004G009082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05AtanDown ^ 2) 2 q11EdgeS004G009082P05AtanP2 q11EdgeS004G009082P05AtanP3 q11EdgeS004G009082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9afcbc1914fb2f67 : q11EdgeS004G009082P05AtanP4 = N3.frac (22430512729357982312729397648631277450967284294352866880272461090087890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanP4_exact : (q11EdgeS004G009082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P05AtanP4 = N3.frac (22430512729357982312729397648631277450967284294352866880272461090087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9afcbc1914fb2f67
  have hBridge2 : q11EdgeS004G009082P05AtanP3 = N3.frac (10306931762371188354093033800495324787147877453369140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_936933e9745a6a0f
  have hBridge3 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge10 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10306931762371188354093033800495324787147877453369140625 : Int) * (2176255091864280625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22430512729357982312729397648631277450967284294352866880272461090087890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P05AtanP3 * (q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (22430512729357982312729397648631277450967284294352866880272461090087890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22430512729357982312729397648631277450967284294352866880272461090087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22430512729357982312729397648631277450967284294352866880272461090087890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P05AtanP3 * (q11EdgeS004G009082P05AtanDown ^ 2)) = q11EdgeS004G009082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05AtanDown ^ 2) 3 q11EdgeS004G009082P05AtanP3 q11EdgeS004G009082P05AtanP4 q11EdgeS004G009082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e823de2ad8904476 : q11EdgeS004G009082P05AtanP5 = N3.frac (48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanP5_exact : (q11EdgeS004G009082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P05AtanP5 = N3.frac (48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e823de2ad8904476
  have hBridge2 : q11EdgeS004G009082P05AtanP4 = N3.frac (22430512729357982312729397648631277450967284294352866880272461090087890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9afcbc1914fb2f67
  have hBridge3 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge10 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22430512729357982312729397648631277450967284294352866880272461090087890625 : Int) * (2176255091864280625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P05AtanP4 * (q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P05AtanP4 * (q11EdgeS004G009082P05AtanDown ^ 2)) = q11EdgeS004G009082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05AtanDown ^ 2) 4 q11EdgeS004G009082P05AtanP4 q11EdgeS004G009082P05AtanP5 q11EdgeS004G009082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_35bfdf5f4bfe6f98 : q11EdgeS004G009082P05AtanP6 = N3.frac (106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanP6_exact : (q11EdgeS004G009082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P05AtanP6 = N3.frac (106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_35bfdf5f4bfe6f98
  have hBridge2 : q11EdgeS004G009082P05AtanP5 = N3.frac (48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e823de2ad8904476
  have hBridge3 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1475213575 : Int) * (1475213575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2176255091864280625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P05AtanDown ^ 2) = (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanDown) := pow_two q11EdgeS004G009082P05AtanDown
  have hBridge10 : (q11EdgeS004G009082P05AtanDown ^ 2) = N3.frac (2176255091864280625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48814517540391871730365278540181955990133626189900180423114210672226864451336765289306640625 : Int) * (2176255091864280625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P05AtanP5 * (q11EdgeS004G009082P05AtanDown ^ 2)) = N3.frac (106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P05AtanP5 * (q11EdgeS004G009082P05AtanDown ^ 2)) = q11EdgeS004G009082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P05AtanDown ^ 2) 5 q11EdgeS004G009082P05AtanP5 q11EdgeS004G009082P05AtanP6 q11EdgeS004G009082P05AtanP5_exact hBridge19
def q11EdgeS004G009082P05AtanSeries : QI := ⟨((3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175 : Rat) / (819 * 2 ^ 520)), ((3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G009082P05AtanShifted : QI := ⟨((623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883 : Rat) / (390529632568359375 * 2 ^ 520)), ((124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS004G009082P05AtanPositive : QI := ⟨((296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991 : Rat) / (78105926513671875 * 2 ^ 520)), ((1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G009082P05AtanValue : QI := ⟨((1215847676201 : Rat) / 1099511627776), ((1215847676203 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d1711e7427c40740 : q11EdgeS004G009082P05AtanSeries.lo = N3.frac (3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_733f63622684c12e : q11EdgeS004G009082P05AtanSeries.hi = N3.frac (3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanSeries_exact : atser q11EdgeS004G009082P05AtanRatio = q11EdgeS004G009082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P05AtanRatio q11EdgeS004G009082P05AtanDown q11EdgeS004G009082P05AtanUp q11EdgeS004G009082P05AtanH0 q11EdgeS004G009082P05AtanP6 q11EdgeS004G009082P05AtanSeries
    q11EdgeS004G009082P05AtanDown_exact q11EdgeS004G009082P05AtanUp_exact q11EdgeS004G009082P05AtanH0_exact q11EdgeS004G009082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P05AtanDown = N3.frac (1475213575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P05AtanUp = N3.frac (184401697) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G009082P05AtanH0 = N3.frac (162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_363167231b8c2ebb
  have hBridge7 : q11EdgeS004G009082P05AtanP6 = N3.frac (106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_35bfdf5f4bfe6f98
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1475213575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1475213575 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (1475213575 : Int) * (162681644702074752398891306463771747667736860167902476517764093830294282592208246916505775398852350729822061533772606064563 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (239990170667827505403608270244841327860920005647566512635124319866023871924911795078181211434288027217294662509106669429570664042725 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanH0) = N3.frac (239990170667827505403608270244841327860920005647566512635124319866023871924911795078181211434288027217294662509106669429570664042725) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1475213575 : Int) * (106232842354176050717109766356743964204873798302936384704544131673582160515362461766117286109983921051025390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (156716131151715467957768812094546988794343908418303717077565867231455872070091699642794695511607223366200923919677734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanP6) = N3.frac (156716131151715467957768812094546988794343908418303717077565867231455872070091699642794695511607223366200923919677734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (156716131151715467957768812094546988794343908418303717077565867231455872070091699642794695511607223366200923919677734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (156716131151715467957768812094546988794343908418303717077565867231455872070091699642794695511607223366200923919677734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanP6) / (13 : Rat)) = N3.frac (156716131151715467957768812094546988794343908418303717077565867231455872070091699642794695511607223366200923919677734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((239990170667827505403608270244841327860920005647566512635124319866023871924911795078181211434288027217294662509106669429570664042725 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (156716131151715467957768812094546988794343908418303717077565867231455872070091699642794695511607223366200923919677734375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanH0) - ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanP6) / (13 : Rat))) = N3.frac (3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((239990170667827505403608270244841327860920005647566512635124319866023871924911795078181211434288027217294662509106669429570664042725 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (156716131151715467957768812094546988794343908418303717077565867231455872070091699642794695511607223366200923919677734375 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (3771694079062755357927287605760848311202852329915010866148303304076640127899981241158184052072246107089000579273908501306800108150629040570737996172107070425 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanH0) + ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanP6) / (13 : Rat))) = N3.frac (3771694079062755357927287605760848311202852329915010866148303304076640127899981241158184052072246107089000579273908501306800108150629040570737996172107070425) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((184401697 : Int) * 1099511627776 - (1475213575 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G009082P05AtanUp - q11EdgeS004G009082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((3771694079062755357927287605760848311202852329915010866148303304076640127899981241158184052072246107089000579273908501306800108150629040570737996172107070425 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanH0) + ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P05AtanUp - q11EdgeS004G009082P05AtanDown)) = N3.frac (3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082P05AtanSeries.lo = N3.frac (3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1711e7427c40740
  have hBridge52 : q11EdgeS004G009082P05AtanSeries.hi = N3.frac (3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_733f63622684c12e
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanH0) - ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanP6) / (13 : Rat))) = q11EdgeS004G009082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanH0) + ((q11EdgeS004G009082P05AtanDown * q11EdgeS004G009082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P05AtanUp - q11EdgeS004G009082P05AtanDown)) = q11EdgeS004G009082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ed64f52671747034 : q11EdgeS004G009082P05AtanShifted.lo = N3.frac (623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ab42179575dc2d5 : q11EdgeS004G009082P05AtanShifted.hi = N3.frac (124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanShifted_exact : atanS q11EdgeS004G009082P05AtanReduced = q11EdgeS004G009082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P05AtanReduced q11EdgeS004G009082P05AtanRatio q11EdgeS004G009082P05AtanIndex q11EdgeS004G009082P05AtanSeries q11EdgeS004G009082P05AtanShifted
    q11EdgeS004G009082P05AtanIndex_exact q11EdgeS004G009082P05AtanRatio_exact q11EdgeS004G009082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P05AtanSeries.lo = N3.frac (3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1711e7427c40740
  have hBridge9 : q11EdgeS004G009082P05AtanSeries.hi = N3.frac (3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_733f63622684c12e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (3771694079062755357927287605760848291456619804798861903469432980163719539812648780451915700298946835925560698442354346314668473688118896429421582292712539175 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G009082P05AtanSeries.lo) = N3.frac (623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (3771694081619467420636085243262376442403455534323112744990914676630289677833160695251572094950776805498000503653806757895232132302000932652075101837958724569 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G009082P05AtanSeries.hi) = N3.frac (124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P05AtanShifted.lo = N3.frac (623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed64f52671747034
  have hBridge21 : q11EdgeS004G009082P05AtanShifted.hi = N3.frac (124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ab42179575dc2d5
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G009082P05AtanSeries.lo) = q11EdgeS004G009082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G009082P05AtanSeries.hi) = q11EdgeS004G009082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7ec8d4b60bf96ffc : q11EdgeS004G009082P05AtanPositive.lo = N3.frac (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afa4c11a0ec78ed4 : q11EdgeS004G009082P05AtanPositive.hi = N3.frac (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P05AtanPositive_exact : atanP q11EdgeS004G009082P05AtanMagnitude = q11EdgeS004G009082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P05AtanMagnitude q11EdgeS004G009082P05AtanReduced q11EdgeS004G009082P05AtanShifted q11EdgeS004G009082P05AtanPositive
    q11EdgeS004G009082P05AtanReduced_exact q11EdgeS004G009082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P05AtanMagnitude = N3.frac (55886275202589990397) (28036928715625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28036928715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036928715624999999 rfl
  have hInt7 : (1 : Int) * 28036928715625000000 < (55886275202589990397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27849346486964990396 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P05AtanShifted.lo = N3.frac (623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed64f52671747034
  have hBridge24 : q11EdgeS004G009082P05AtanShifted.hi = N3.frac (124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ab42179575dc2d5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) - (124659304556123317696854940401435005582931338552820828689005630814795077720349976744887918102900951486199611024485527267505349344531508688807541345364552969091606243217693321 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P05AtanShifted.hi) = N3.frac (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (623296522779397453168608535568440490394614309519232965121285613975844564654240335202760600947581057993419554385207674192749560091393479872303824312180845637391448982380460883 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P05AtanShifted.lo) = N3.frac (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P05AtanPositive.lo = N3.frac (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec8d4b60bf96ffc
  have hBridge46 : q11EdgeS004G009082P05AtanPositive.hi = N3.frac (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afa4c11a0ec78ed4
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P05AtanShifted.hi) = q11EdgeS004G009082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P05AtanShifted.lo) = q11EdgeS004G009082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P05AtanValue_exact : atanI q11EdgeS004G009082P05AtanArgument = q11EdgeS004G009082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P05AtanArgument q11EdgeS004G009082P05AtanMagnitude q11EdgeS004G009082P05AtanPositive q11EdgeS004G009082P05AtanValue
    q11EdgeS004G009082P05AtanMagnitude_exact q11EdgeS004G009082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P05AtanArgument = N3.frac (55886275202589990397) (28036928715625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28036928715625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036928715624999999 rfl
  have hInt7 : (0 : Int) * 28036928715625000000 ≤ (55886275202589990397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55886275202589990397 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P05AtanPositive.lo = N3.frac (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ec8d4b60bf96ffc
  have hBridge10 : q11EdgeS004G009082P05AtanPositive.hi = N3.frac (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afa4c11a0ec78ed4
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1215847676201 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25633432835805879424121320983886319101972350823876154124232432143317389381020329636144751372057417178888539812723484401395803417163577691976645914958705424916470226030166016 rfl
  have hInt13 : (296456567779522081029926307377935875452149258064123290545317684215616143264826416938904917309824273086285422175475438085407909118372711227685254508792082378971755933730415991 : Int) * 1099511627776 < ((1215847676201 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 242457257950888139729958915186294051464570632747050852134449130903755968544522516408795069189434133291769079617323685414259089893944435999090960494611188975083529773969833983 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P05AtanPositive.lo) = N3.frac (1215847676201) 1099511627776 := root129_rdn_cert (1215847676201 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1215847676203 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128167173022094351674713425324538844345523203258636990739066804026563461589697618363119843039131026741664432690016674317308206991558556218562825043508664564090917203803635711 rfl
  have hInt17 : (1482282838898829540471999970598081265259640679469742140314494535765484715428108672292380410064183636020129107128634441333583172708878798955551527291380031445202052062599333037 : Int) * 1099511627776 ≤ (1215847676203 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1212286280911375744095687755526363008487191714595998040554341011208803328038016611861579259768326725611623664460219174760966259563981512236775207004340807435909082796196364288 rfl
  have hBridge18 : (rup q11EdgeS004G009082P05AtanPositive.hi) = N3.frac (1215847676203) 1099511627776 := root129_rup_cert (1215847676203 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P05AtanValue.lo = N3.frac (1215847676201) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082P05AtanValue.hi = N3.frac (1215847676203) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1215847676201 : Int) * 1099511627776 = (1215847676201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P05AtanPositive.lo) = q11EdgeS004G009082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1215847676203 : Int) * 1099511627776 = (1215847676203 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P05AtanPositive.hi) = q11EdgeS004G009082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P05 : EV := ⟨⟨((-12272757729 : Rat) / 137438953472), ((-24545515457 : Rat) / 274877906944)⟩, ⟨((414180052541 : Rat) / 1099511627776), ((207090026271 : Rat) / 549755813888)⟩, ⟨((1215847676201 : Rat) / 1099511627776), ((1215847676203 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082P05AtU_exact : edge q11EdgeS004G009082P05U q11EdgeS004G009082Y = q11EdgeS004G009082P05 := by
  refine q11Edge082_exact q11EdgeS004G009082P05U q11EdgeS004G009082Y q11EdgeS004G009082P05LogArgument q11EdgeS004G009082P05AtanArgument q11EdgeS004G009082P05LogValue q11EdgeS004G009082P05AtanValue q11EdgeS004G009082P05
    q11EdgeS004G009082P05LogArgument_exact q11EdgeS004G009082P05AtanArgument_exact q11EdgeS004G009082P05LogValue_exact q11EdgeS004G009082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P05U = N3.frac (55886275202589990397) (42899836419635202500) := rfl
  have hBridge5 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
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
  have hInt17 : 0 < (42899836419635202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42899836419635202499 rfl
  have hInt18 : (0 : Int) * 42899836419635202500 ≤ (55886275202589990397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55886275202589990397 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P05LogValue.lo = N3.frac (414180052541) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G009082P05LogValue.hi = N3.frac (207090026271) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (414180052541 : Int) * (1099511627776 : Int) = (414180052541 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.lo) = N3.frac (414180052541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (207090026271 : Int) * (549755813888 : Int) = (207090026271 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.hi) = N3.frac (207090026271) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P05AtanValue.lo = N3.frac (1215847676201) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082P05AtanValue.hi = N3.frac (1215847676203) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((414180052541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-685331575235 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.lo) - (1 : Rat)) = N3.frac (-685331575235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (9433773794615445861777276928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55886275202589990397 : Int) * (-685331575235 : Int) * (9433773794615445861777276928000 : Int) = (-7660125803721543374123906603659 : Int) * 42899836419635202500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.lo) - (1 : Rat))) = N3.frac (-7660125803721543374123906603659) (9433773794615445861777276928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (1215847676201 : Int) * (1179221724326930732722159616 : Int) = (852215865667643595233515625 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P05AtanValue.lo) = N3.frac (852215865667643595233515625) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9433773794615445861777276928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (9433773794615445861777276928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7660125803721543374123906603659 : Int) * 1179221724326930732722159616 + (852215865667643595233515625 : Int) * 9433773794615445861777276928000) * (9433773794615445861777276928000 : Int) = (-842398878380394612255781603659 : Int) * 9433773794615445861777276928000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P05AtanValue.lo)) = N3.frac (-842398878380394612255781603659) (9433773794615445861777276928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((207090026271 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-342665787617 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.hi) - (1 : Rat)) = N3.frac (-342665787617) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (42899836419635202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (55886275202589990397 : Int) * (-342665787617 : Int) * (23584434486538614654443192320000 : Int) = (-19150314509275915297708471513949 : Int) * 42899836419635202500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.hi) - (1 : Rat))) = N3.frac (-19150314509275915297708471513949) (23584434486538614654443192320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (1215847676203 : Int) * (1179221724326930732722159616 : Int) = (852215865669045441669296875 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P05AtanValue.hi) = N3.frac (852215865669045441669296875) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19150314509275915297708471513949 : Int) * 1179221724326930732722159616 + (852215865669045441669296875 : Int) * 23584434486538614654443192320000) * (23584434486538614654443192320000 : Int) = (-2105997195895006464322534013949 : Int) * 23584434486538614654443192320000 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P05AtanValue.hi)) = N3.frac (-2105997195895006464322534013949) (23584434486538614654443192320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9433773794615445861777276928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-98182061832 : Int) * 9433773794615445861777276928000 ≤ (-842398878380394612255781603659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7330639616690338451220244463616 rfl
  have hInt80 : (-842398878380394612255781603659 : Int) * 1099511627776 < ((-98182061832 : Int)+1) * 9433773794615445861777276928000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103134177925107410557032464383 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P05AtanValue.lo))) = N3.frac (-98182061832) 1099511627776 := root129_rdn_cert (-98182061832 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23584434486538614654443192320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-98182061828 : Int)-1) * 23584434486538614654443192320000 < (-2105997195895006464322534013949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9124029421235135176185873432575 rfl
  have hInt84 : (-2105997195895006464322534013949 : Int) * 1099511627776 ≤ (-98182061828 : Int) * 23584434486538614654443192320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14460405065303479478257318887424 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P05AtanValue.hi))) = N3.frac (-98182061828) 1099511627776 := root129_rup_cert (-98182061828 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P05.g.lo = N3.frac (-12272757729) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-98182061832 : Int) * 137438953472 = (-12272757729 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P05AtanValue.lo))) = q11EdgeS004G009082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P05.g.hi = N3.frac (-24545515457) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-98182061828 : Int) * 274877906944 = (-24545515457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P05AtanValue.hi))) = q11EdgeS004G009082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P05.l.lo = N3.frac (414180052541) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (414180052541 : Int) * 1099511627776 = (414180052541 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.lo) = q11EdgeS004G009082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P05.l.hi = N3.frac (207090026271) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (207090026271 : Int) * 549755813888 = (207090026271 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P05LogValue.hi) = q11EdgeS004G009082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P05.a.lo = N3.frac (1215847676201) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1215847676201 : Int) * 1099511627776 = (1215847676201 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082P05AtanValue.lo = q11EdgeS004G009082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P05.a.hi = N3.frac (1215847676203) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1215847676203 : Int) * 1099511627776 = (1215847676203 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082P05AtanValue.hi = q11EdgeS004G009082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P05_exact : edge (q11EdgeS004G009082X - pinnedEdge 5) q11EdgeS004G009082Y = q11EdgeS004G009082P05 := by
  rw [q11EdgeS004G009082P05U_exact]
  exact q11EdgeS004G009082P05AtU_exact

end Li2Lean.P0.Q11Data
end
